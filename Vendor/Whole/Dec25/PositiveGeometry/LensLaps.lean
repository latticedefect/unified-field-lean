import Vendor.Whole.Dec25.PositiveGeometry.LensIndex

/-!
# The row taken `m` times around has exactly `m` negative squares

Tom, 2026-12-25: "prove the index m for the row taken m times around".

`LensIndex.tri_index_one`: the row of lenses of a triangulation of an `n`-gon, once around, has exactly one negative square,
and the light of its bench comes back to the axis once (`tri_focus`), upside down (`tri_bench`). Here the bench is taken
`m` times around: the lens at the place `j` has `T.count (j mod n)` triangles, `m n` places in all.

* `chainForm c K y = Σ_{j<K} (c_j y_j² − 2 y_j y_{j+1})`, the form of any chain of `K` lenses (with `y_K = 0`), and its
  operator `chainOp c K` on `ℝᴷ`: `form_chainOp`.
* **`lap_bench`**: the bench taken `m` times around is `(−1)^m`: the light comes back upside down once per lap.
* **`lap_blocks`**: the form of `m` laps is the sum of the `m` rows (`rowForm`) minus the `m − 1` links between them.
* **`lap_sq`**: `Σ_{k<m} (2a_k² + 2a_k a_{k+1}) = a_0² − a_m² + Σ_{k<m} (a_k + a_{k+1})²`, the identity behind both halves.
* **`lap_neg`**: the ground ray of `LensIndex` put in every lap, with weights `t_k`, has the form
  `−(t_0² + Σ (t_k + t_{k+1})²)` (with `t_m = 0`): an `m`-dimensional negative-definite space, `hasNeg_laps`.
* **`lap_pos`**: on the `m` hyperplanes `y_{kn} + y_{kn+N} = 0`, one per lap, the form is at least
  `a_0² + Σ (a_k + a_{k+1})²` by `row_form_ge` in each lap, and positive definite: `hasPos_laps`, `m n − m` squares.
* **`lap_index`**: so, by `IndexFlow/InertiaFlow`'s `not_hasNeg_and_hasPos`, `HasNeg (lapOp T m) m` and
  `¬ HasNeg (lapOp T m) (m + 1)`: **exactly `m` negative squares, one per time the light comes back upside down.**

**Triviality check.** The two halves are mirror images: the same quadratic form in the lap weights, `t_0² + Σ (t_k + t_{k+1})²`,
appears with the sign `−` on the ground rays and `+` on the lap hyperplanes; what makes it exact is `row_form_ge` and
`row_form_ground` of `LensIndex`, which are not restated. Numbers: 1,500 cases (300 random triangulations up to 9 vertices,
`m = 1, …, 5`), index `m` every time. Not here: the determinant of the `m`-lap row.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

namespace RH.LensLaps

open Finset RH.PositiveGeometry RH.PenroseFocusing RH.LensIndex YangMills.InertiaFlow Module
open scoped MatrixGroups

/-! ## 1. A chain of lenses and its operator -/

/-- Extension by zero. -/
def extK {K : ℕ} (x : Fin K → ℝ) (j : ℕ) : ℝ := if h : j < K then x ⟨j, h⟩ else 0

theorem extK_fin {K : ℕ} (x : Fin K → ℝ) (i : Fin K) : extK x i = x i := by simp [extK, i.isLt]

theorem extK_ge {K : ℕ} (x : Fin K → ℝ) {j : ℕ} (h : K ≤ j) : extK x j = 0 := by simp [extK, not_lt.2 h]

theorem extK_add {K : ℕ} (x y : Fin K → ℝ) (j : ℕ) : extK (x + y) j = extK x j + extK y j := by
  simp only [extK]; split_ifs <;> simp

theorem extK_smul {K : ℕ} (a : ℝ) (x : Fin K → ℝ) (j : ℕ) : extK (a • x) j = a * extK x j := by
  simp only [extK]; split_ifs <;> simp

/-- **The form of a chain of `K` lenses**, `Σ_{j<K} (c_j y_j² − 2 y_j y_{j+1})`. -/
def chainForm (c : ℕ → ℝ) (K : ℕ) (y : ℕ → ℝ) : ℝ := ∑ j ∈ range K, (c j * y j ^ 2 - 2 * (y j * y (j + 1)))

def chainFun (c : ℕ → ℝ) (K : ℕ) (x : Fin K → ℝ) : Fin K → ℝ := fun i =>
  c i * x i - extK x (i + 1) - (if 0 < (i : ℕ) then extK x (i - 1) else 0)

def chainLin (c : ℕ → ℝ) (K : ℕ) : (Fin K → ℝ) →ₗ[ℝ] (Fin K → ℝ) where
  toFun := chainFun c K
  map_add' x y := by
    funext i
    simp only [chainFun, extK_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' a x := by
    funext i
    simp only [chainFun, extK_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The operator of a chain of lenses on `ℝᴷ`. -/
def chainOp (c : ℕ → ℝ) (K : ℕ) : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).symm.toLinearMap ∘ₗ chainLin c K ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).toLinearMap)

theorem chainOp_apply (c : ℕ → ℝ) (K : ℕ) (u : EuclideanSpace ℝ (Fin K)) :
    (chainOp c K u).ofLp = chainFun c K u.ofLp := rfl

/-- **The form of the operator is the chain's form.** -/
theorem form_chainOp (c : ℕ → ℝ) (K : ℕ) (u : EuclideanSpace ℝ (Fin K)) :
    form (chainOp c K) u = chainForm c K (extK u.ofLp) := by
  set x := u.ofLp with hx
  have hin : form (chainOp c K) u = ∑ i : Fin K, x i * chainFun c K x i := by
    unfold form
    rw [EuclideanSpace.inner_eq_star_dotProduct, chainOp_apply]
    simp [dotProduct, mul_comm, hx, star_trivial]
  rw [hin]
  have hsum : ∑ i : Fin K, x i * chainFun c K x i = ∑ i ∈ range K,
      extK x i * (c i * extK x i - extK x (i + 1) - (if 0 < i then extK x (i - 1) else 0)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => extK x i * (c i * extK x i - extK x (i + 1) -
      (if 0 < i then extK x (i - 1) else 0)))]
    refine sum_congr rfl fun i _ => ?_
    simp only [chainFun, extK_fin]
  rw [hsum]
  have hzero : ∑ i ∈ range K, extK x i * extK x (i + 1) -
      ∑ i ∈ range K, extK x i * (if 0 < i then extK x (i - 1) else 0) = 0 := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [sum_range_succ (fun i => extK x i * extK x (i + 1)), extK_ge x (le_refl (K' + 1)), mul_zero, add_zero,
      sum_range_succ']
    simp only [lt_irrefl, if_false, mul_zero, add_zero, Nat.succ_pos, if_true, Nat.add_sub_cancel]
    rw [← sum_sub_distrib]
    exact sum_eq_zero fun i _ => by ring
  unfold chainForm
  have e : ∑ i ∈ range K,
      extK x i * (c i * extK x i - extK x (i + 1) - (if 0 < i then extK x (i - 1) else 0)) =
      ∑ i ∈ range K, (c i * extK x i ^ 2 - 2 * (extK x i * extK x (i + 1))) +
        (∑ i ∈ range K, extK x i * extK x (i + 1) -
          ∑ i ∈ range K, extK x i * (if 0 < i then extK x (i - 1) else 0)) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e, hzero, add_zero]

/-! ## 2. The row taken `m` times around -/

/-- The triangles at the place `j` of the row taken around and around. -/
def lapCount (T : Tri) (j : ℕ) : ℝ := T.count (j % (T.sides + 1))

/-- The operator of the row taken `m` times around, on `ℝ^{m n}`. -/
def lapOp (T : Tri) (m : ℕ) := chainOp (lapCount T) (m * (T.sides + 1))

theorem bench_add (a : ℕ → ℝ) (k : ℕ) : ∀ j, bench a (k + j) = bench (fun i => a (k + i)) j * bench a k
  | 0 => by simp [bench]
  | j + 1 => by
    rw [show k + (j + 1) = (k + j) + 1 from rfl, bench, bench_add a k j, bench]
    simp only [mul_assoc]

theorem bench_congr {a b : ℕ → ℝ} : ∀ j, (∀ i < j, a i = b i) → bench a j = bench b j
  | 0, _ => rfl
  | j + 1, h => by rw [bench, bench, h j (by omega), bench_congr j fun i hi => h i (by omega)]

/-- **Taken `m` times around, the bench is `(−1)^m`**: the light comes back upside down once per lap. -/
theorem lap_bench (T : Tri) (m : ℕ) : bench (lapCount T) (m * (T.sides + 1)) = (-1) ^ m := by
  induction m with
  | zero => simp [bench]
  | succ m ih =>
    have hshift : (fun i => lapCount T (m * (T.sides + 1) + i)) = lapCount T := by
      funext i
      simp only [lapCount]
      rw [Nat.mul_comm, Nat.mul_add_mod]
    have hone : bench (lapCount T) (T.sides + 1) = -1 := by
      rw [← tri_bench T]
      exact bench_congr _ fun i hi => by simp [lapCount, Nat.mod_eq_of_lt hi]
    rw [Nat.succ_mul, bench_add, hshift, hone, ih, pow_succ, neg_one_mul, mul_neg_one]

/-- **The form of `m` laps is the sum of the rows minus the links between them.** -/
theorem lap_blocks (T : Tri) (m : ℕ) (y : ℕ → ℝ) :
    chainForm (lapCount T) (m * (T.sides + 1)) y =
      ∑ k ∈ range m, (rowForm T (fun i => y (k * (T.sides + 1) + i)) -
        2 * (y (k * (T.sides + 1) + T.sides) * y ((k + 1) * (T.sides + 1)))) := by
  induction m with
  | zero => simp [chainForm]
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    conv_lhs => rw [show (m + 1) * (T.sides + 1) = m * (T.sides + 1) + (T.sides + 1) by ring]
    unfold chainForm
    rw [sum_range_add]
    congr 1
    have hmod : ∀ i, (m * (T.sides + 1) + i) % (T.sides + 1) = i % (T.sides + 1) := fun i => by
      rw [Nat.mul_comm, Nat.mul_add_mod]
    unfold rowForm lapCount
    rw [sum_sub_distrib, ← mul_sum, sum_range_succ (fun i => y (m * (T.sides + 1) + i) * y (m * (T.sides + 1) + i + 1)) T.sides]
    have h1 : ∑ i ∈ range (T.sides + 1), (T.count ((m * (T.sides + 1) + i) % (T.sides + 1)) : ℝ) * y (m * (T.sides + 1) + i) ^ 2 =
        ∑ i ∈ range (T.sides + 1), (T.count i : ℝ) * y (m * (T.sides + 1) + i) ^ 2 :=
      sum_congr rfl fun i hi => by rw [hmod, Nat.mod_eq_of_lt (mem_range.1 hi)]
    have h2 : ∑ i ∈ range T.sides, y (m * (T.sides + 1) + i) * y (m * (T.sides + 1) + (i + 1)) =
        ∑ i ∈ range T.sides, y (m * (T.sides + 1) + i) * y (m * (T.sides + 1) + i + 1) := rfl
    have h3 : y ((m + 1) * (T.sides + 1)) = y (m * (T.sides + 1) + T.sides + 1) := by congr 1; ring
    rw [h1, h2, h3]
    ring

/-- The identity behind both halves. -/
theorem lap_sq (a : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ range m, (2 * a k ^ 2 + 2 * (a k * a (k + 1))) = a 0 ^ 2 - a m ^ 2 + ∑ k ∈ range m, (a k + a (k + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, sum_range_succ]; ring

theorem lap_sq_nonneg (a : ℕ → ℝ) (m : ℕ) (hm : a m = 0) : 0 ≤ ∑ k ∈ range m, (2 * a k ^ 2 + 2 * (a k * a (k + 1))) := by
  rw [lap_sq, hm]
  have := sum_nonneg fun k (_ : k ∈ range m) => sq_nonneg (a k + a (k + 1))
  nlinarith [sq_nonneg (a 0)]

theorem lap_sq_pos (a : ℕ → ℝ) (m : ℕ) (hm : a m = 0) (h : ∃ k < m, a k ≠ 0) :
    0 < ∑ k ∈ range m, (2 * a k ^ 2 + 2 * (a k * a (k + 1))) := by
  rw [lap_sq, hm]
  by_contra hle
  push_neg at hle
  have hnn : ∀ k ∈ range m, 0 ≤ (a k + a (k + 1)) ^ 2 := fun k _ => sq_nonneg _
  have hs := sum_nonneg hnn
  have ha0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0)]
  have hsum : ∑ k ∈ range m, (a k + a (k + 1)) ^ 2 = 0 := by nlinarith [sq_nonneg (a 0)]
  have hall := (sum_eq_zero_iff_of_nonneg hnn).1 hsum
  have hz : ∀ k ≤ m, a k = 0 := by
    intro k
    induction k with
    | zero => intro _; exact ha0
    | succ k ih =>
      intro hk
      have := hall k (mem_range.2 (by omega))
      have hsq : a k + a (k + 1) = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
      rw [ih (by omega), zero_add] at hsq
      exact hsq
  obtain ⟨k, hk, hak⟩ := h
  exact hak (hz k hk.le)

theorem rowForm_smul (T : Tri) (s : ℝ) (f : ℕ → ℝ) : rowForm T (fun i => s * f i) = s ^ 2 * rowForm T f := by
  have e1 : ∑ j ∈ range (T.sides + 1), (T.count j : ℝ) * (s * f j) ^ 2 =
      s ^ 2 * ∑ j ∈ range (T.sides + 1), (T.count j : ℝ) * f j ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ j ∈ range T.sides, s * f j * (s * f (j + 1)) = s ^ 2 * ∑ j ∈ range T.sides, f j * f (j + 1) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  show ∑ j ∈ range (T.sides + 1), (T.count j : ℝ) * (s * f j) ^ 2 - 2 * ∑ j ∈ range T.sides, s * f j * (s * f (j + 1)) =
    s ^ 2 * (∑ j ∈ range (T.sides + 1), (T.count j : ℝ) * f j ^ 2 - 2 * ∑ j ∈ range T.sides, f j * f (j + 1))
  rw [e1, e2]
  ring

/-- **The ground ray in every lap**: `y_j = t_{⌊j/n⌋} g_{j mod n}` has the form `−(2Σ t_k² + 2Σ t_k t_{k+1})`. -/
theorem lap_neg (T : Tri) (m : ℕ) (t : ℕ → ℝ) (hm : t m = 0) (h : ∃ k < m, t k ≠ 0) :
    chainForm (lapCount T) (m * (T.sides + 1)) (fun j => t (j / (T.sides + 1)) * ground T (j % (T.sides + 1))) < 0 := by
  have hn : 0 < T.sides + 1 := Nat.succ_pos _
  rw [lap_blocks]
  have hdiv : ∀ k i, i < T.sides + 1 → (k * (T.sides + 1) + i) / (T.sides + 1) = k := fun k i hi => by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hi, add_zero]
  have hmod : ∀ k i, i < T.sides + 1 → (k * (T.sides + 1) + i) % (T.sides + 1) = i := fun k i hi => by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hblock : ∀ k, rowForm T (fun i => t ((k * (T.sides + 1) + i) / (T.sides + 1)) * ground T ((k * (T.sides + 1) + i) % (T.sides + 1))) =
      -2 * t k ^ 2 := fun k => by
    rw [rowForm_congr T (y := fun i => t k * ground T i) fun j hj => by
      simp only [hdiv k j (by omega), hmod k j (by omega)], rowForm_smul, row_form_ground]
    ring
  have hlink : ∀ k, t ((k * (T.sides + 1) + T.sides) / (T.sides + 1)) * ground T ((k * (T.sides + 1) + T.sides) % (T.sides + 1)) *
      (t ((k + 1) * (T.sides + 1) / (T.sides + 1)) * ground T ((k + 1) * (T.sides + 1) % (T.sides + 1))) = t k * t (k + 1) := fun k => by
    rw [hdiv k T.sides (by omega), hmod k T.sides (by omega), ground_sides, Nat.mul_div_cancel _ hn, Nat.mul_mod_left,
      ground_zero]
    ring
  simp only [hblock, hlink]
  have := lap_sq_pos t m hm h
  have e : ∑ k ∈ range m, (-2 * t k ^ 2 - 2 * (t k * t (k + 1))) = -∑ k ∈ range m, (2 * t k ^ 2 + 2 * (t k * t (k + 1))) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e]
  linarith

/-- **On the lap hyperplanes `y_{kn} + y_{kn+N} = 0` the form of `m` laps is positive definite.** -/
theorem lap_pos (T : Tri) (m : ℕ) (y : ℕ → ℝ) (hend : y (m * (T.sides + 1)) = 0)
    (hcon : ∀ k < m, y (k * (T.sides + 1)) + y (k * (T.sides + 1) + T.sides) = 0)
    (hy : ∃ j < m * (T.sides + 1), y j ≠ 0) : 0 < chainForm (lapCount T) (m * (T.sides + 1)) y := by
  have hn : 0 < T.sides + 1 := Nat.succ_pos _
  rw [lap_blocks]
  set a : ℕ → ℝ := fun k => y (k * (T.sides + 1)) with ha
  -- the form is the sum of the rows' excesses plus the lap form of `a`
  have split : ∑ k ∈ range m, (rowForm T (fun i => y (k * (T.sides + 1) + i)) -
        2 * (y (k * (T.sides + 1) + T.sides) * y ((k + 1) * (T.sides + 1)))) =
      ∑ k ∈ range m, (rowForm T (fun i => y (k * (T.sides + 1) + i)) + 2 * (a k * y (k * (T.sides + 1) + T.sides))) +
        ∑ k ∈ range m, (2 * a k ^ 2 + 2 * (a k * a (k + 1))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hb : y (k * (T.sides + 1) + T.sides) = -a k := by
      have := hcon k (mem_range.1 hk); simp only [ha]; linarith
    simp only [ha] at hb ⊢
    rw [hb]
    ring
  rw [split]
  have hexc : ∀ k ∈ range m, 0 ≤ rowForm T (fun i => y (k * (T.sides + 1) + i)) + 2 * (a k * y (k * (T.sides + 1) + T.sides)) :=
    fun k _ => by
      have := row_form_ge T (fun i => y (k * (T.sides + 1) + i))
      simp only [add_zero] at this
      simp only [ha]
      linarith
  have hS := sum_nonneg hexc
  have ham : a m = 0 := hend
  by_cases hak : ∃ k < m, a k ≠ 0
  · have := lap_sq_pos a m ham hak
    linarith
  · push_neg at hak
    have := lap_sq_nonneg a m ham
    obtain ⟨j, hj, hyj⟩ := hy
    set k := j / (T.sides + 1)
    set i := j % (T.sides + 1)
    have hk : k < m := (Nat.div_lt_iff_lt_mul hn).2 hj
    have hji : j = k * (T.sides + 1) + i := by rw [Nat.mul_comm]; exact (Nat.div_add_mod j (T.sides + 1)).symm
    have hi : i ≤ T.sides := Nat.lt_succ_iff.1 (Nat.mod_lt _ hn)
    have hpos : 0 < rowForm T (fun i => y (k * (T.sides + 1) + i)) + 2 * (a k * y (k * (T.sides + 1) + T.sides)) := by
      have h0 : a k = 0 := hak k hk
      rw [h0, zero_mul, mul_zero, add_zero]
      refine row_form_pos T _ ?_ ⟨i, hi, ?_⟩
      · have := hcon k hk
        simpa [ha] using this
      · rw [← hji]; exact hyj
    have := single_le_sum hexc (mem_range.2 hk)
    linarith

/-! ## 3. Exactly `m` negative squares -/

/-- The lap weights spread over the row: `t ↦ (t_{⌊j/n⌋} g_{j mod n})_j`. -/
def lapEmb (T : Tri) (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m * (T.sides + 1))) where
  toFun t := WithLp.toLp 2 fun j => extK t ((j : ℕ) / (T.sides + 1)) * ground T ((j : ℕ) % (T.sides + 1))
  map_add' s t := by
    ext j
    simp [extK_add, add_mul]
  map_smul' a t := by
    ext j
    simp [extK_smul, mul_assoc]

theorem extK_lapEmb (T : Tri) (m : ℕ) (t : Fin m → ℝ) (j : ℕ) :
    extK (lapEmb T m t).ofLp j = extK t (j / (T.sides + 1)) * ground T (j % (T.sides + 1)) := by
  have hn : 0 < T.sides + 1 := Nat.succ_pos _
  by_cases hj : j < m * (T.sides + 1)
  · simp [extK, hj, lapEmb]
  · rw [extK_ge _ (not_lt.1 hj), extK_ge t ((Nat.le_div_iff_mul_le hn).2 (not_lt.1 hj)), zero_mul]

theorem lapEmb_injective (T : Tri) (m : ℕ) : Function.Injective (lapEmb T m) := by
  have hn : 0 < T.sides + 1 := Nat.succ_pos _
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  funext k
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin (m * (T.sides + 1))) => extK v.ofLp (k * (T.sides + 1))) ht
  simp only at h
  rw [extK_lapEmb, Nat.mul_div_cancel _ hn, Nat.mul_mod_left, ground_zero, mul_one, extK_fin] at h
  rw [h]
  simp [extK]

/-- **`m` negative squares**: the ground ray in each lap. -/
theorem hasNeg_laps (T : Tri) (m : ℕ) : HasNeg (lapOp T m) m := by
  refine ⟨LinearMap.range (lapEmb T m), by rw [LinearMap.finrank_range_of_inj (lapEmb_injective T m), Module.finrank_fin_fun],
    fun v hv hv0 => ?_⟩
  obtain ⟨t, rfl⟩ := hv
  rw [lapOp, form_chainOp, show extK (lapEmb T m t).ofLp = fun j => extK t (j / (T.sides + 1)) * ground T (j % (T.sides + 1))
    from funext (extK_lapEmb T m t)]
  refine lap_neg T m (extK t) (extK_ge t le_rfl) ?_
  by_contra hall
  push_neg at hall
  apply hv0
  have : t = 0 := funext fun k => by
    have := hall k k.isLt
    rwa [extK_fin] at this
  rw [this, map_zero]

/-- The two ends of every lap. -/
def endMap (T : Tri) (m : ℕ) : EuclideanSpace ℝ (Fin (m * (T.sides + 1))) →ₗ[ℝ] (Fin m → ℝ) where
  toFun u := fun k => extK u.ofLp ((k : ℕ) * (T.sides + 1)) + extK u.ofLp ((k : ℕ) * (T.sides + 1) + T.sides)
  map_add' u v := by
    funext k
    simp only [WithLp.ofLp_add, extK_add, Pi.add_apply]
    ring
  map_smul' a u := by
    funext k
    simp only [WithLp.ofLp_smul, extK_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **`m n − m` positive squares**: the lap hyperplanes. -/
theorem hasPos_laps (T : Tri) (m : ℕ) : HasPos (lapOp T m) (m * (T.sides + 1) - m) := by
  have hn : 0 < T.sides + 1 := Nat.succ_pos _
  have hN : 0 < T.sides := T.sides_pos
  have hsurj : LinearMap.range (endMap T m) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun s => ⟨WithLp.toLp 2 fun j => if (j : ℕ) % (T.sides + 1) = 0 then
      extK s ((j : ℕ) / (T.sides + 1)) else 0, ?_⟩
    funext k
    have hk1 : (k : ℕ) * (T.sides + 1) < m * (T.sides + 1) := Nat.mul_lt_mul_of_pos_right k.isLt hn
    have hk2 : (k : ℕ) * (T.sides + 1) + T.sides < m * (T.sides + 1) := by
      have := k.isLt
      calc (k : ℕ) * (T.sides + 1) + T.sides < (k + 1) * (T.sides + 1) := by
            have : ((k : ℕ) + 1) * (T.sides + 1) = (k : ℕ) * (T.sides + 1) + T.sides + 1 := by ring
            omega
        _ ≤ m * (T.sides + 1) := Nat.mul_le_mul_right _ this
    have hmod2 : ((k : ℕ) * (T.sides + 1) + T.sides) % (T.sides + 1) = T.sides := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
    simp only [endMap, LinearMap.coe_mk, AddHom.coe_mk, extK, hk1, hk2, dif_pos, WithLp.ofLp_toLp, Nat.mul_mod_left,
      if_true, Nat.mul_div_cancel _ hn, hmod2, hN.ne', if_false, add_zero]
    simp [extK, k.isLt]
  have hrk := LinearMap.finrank_range_add_finrank_ker (endMap T m)
  rw [hsurj, finrank_top, Module.finrank_fin_fun, finrank_euclideanSpace_fin] at hrk
  refine ⟨LinearMap.ker (endMap T m), by omega, fun v hv hv0 => ?_⟩
  rw [LinearMap.mem_ker] at hv
  rw [lapOp, form_chainOp]
  refine lap_pos T m _ (extK_ge _ le_rfl) (fun k hk => ?_) ?_
  · have := congrFun hv ⟨k, hk⟩
    simpa [endMap] using this
  · by_contra hall
    push_neg at hall
    apply hv0
    ext i
    have := hall i i.isLt
    rw [extK_fin] at this
    simpa using this

/-- **Exactly `m` negative squares.** The row of lenses taken `m` times around has `m` negative directions, one per lap, and
no `m + 1` (`not_hasNeg_and_hasPos`). -/
theorem lap_index (T : Tri) (m : ℕ) : HasNeg (lapOp T m) m ∧ ¬ HasNeg (lapOp T m) (m + 1) :=
  ⟨hasNeg_laps T m, fun h => not_hasNeg_and_hasPos (lapOp T m) m
    ⟨h, by rw [finrank_euclideanSpace_fin]; exact hasPos_laps T m⟩⟩

end RH.LensLaps

#print axioms RH.LensLaps.form_chainOp
#print axioms RH.LensLaps.lap_bench
#print axioms RH.LensLaps.lap_blocks
#print axioms RH.LensLaps.lap_sq
#print axioms RH.LensLaps.lap_neg
#print axioms RH.LensLaps.lap_pos
#print axioms RH.LensLaps.hasNeg_laps
#print axioms RH.LensLaps.hasPos_laps
#print axioms RH.LensLaps.lap_index
