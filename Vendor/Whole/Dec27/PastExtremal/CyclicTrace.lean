import Vendor.Whole.Dec27.PastExtremal.SerreTrace

/-!
# The cyclic Hecke matrices and the trace limit

Tom, 2026-12-27: "Build them".

`SerreTrace.lean` reduced `SerreMoments q` to the limit `Tr p_k(count)/h → [k even]` of the Hecke polynomials
`p_k = RH.GapSurvival.heckeMat`. On a supersingular network `p_k = T(ℓ^k)` counts all sublattices of index `ℓ^k`; its cyclic
part counts the cyclic ones, the non-backtracking walks. Here:

* **`cycMat`**: the cyclic Hecke matrices `c₀ = 1`, `c₁ = T`, `c₂ = T² − (q + 1)`, `c_{k+3} = T c_{k+2} − q c_{k+1}`.
* **`heckeMat_add_two`**: `p_{k+2} = c_{k+2} + p_k`, so `p_k = Σ_{m ≡ k (2)} c_m`: the sublattices of index `ℓ^k` are the
  cyclic ones of index `ℓ^m` scaled by `ℓ^{(k−m)/2}`.
* **`abs_trace_heckeMat_sub_le`**: `|Tr p_k − h·[k even]| ≤ Σ_{1 ≤ m ≤ k} |Tr c_m|`.
* **`rowAbs_cycMat_le`**: for nonnegative counts with row sums `q + 1`, every row of `c_m` has absolute sum at most
  `(2q + 2)^m`, whatever the size of the network.
* **`trace_limit_of_loops`**: so if the number of classes tends to infinity and, for each `m ≥ 1`, the classes with a loop
  of `c_m` (`c_m(x, x) ≠ 0`) stay bounded in number, then `Tr p_k/h → [k even]` for every `k`, and with Ramanujan networks
  `SerreMoments q` holds (`serreMoments_of_loops`).

**What is left.** On the supersingular networks a loop of `c_m` at `x` is a cyclic self-isogeny of degree `ℓ^m` of `E_x`,
so `j(x)` is a root of `Φ_{ℓ^m}(X, X)`, of degree independent of the level. Proving that from the FLT body needs the Hecke
relation for the cyclic correspondences; it is the arithmetic input, and it is not here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PastExtremal

open Real Filter Topology Matrix YangMills RH.GapSurvival

/-! ## The cyclic matrices -/

/-- **The cyclic Hecke matrices**: `c₀ = 1`, `c₁ = T`, `c₂ = T² − (q + 1)`, `c_{k+3} = T c_{k+2} − q c_{k+1}`. -/
def cycMat {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] (q : R) (T : Matrix ι ι R) :
    ℕ → Matrix ι ι R
  | 0 => 1
  | 1 => T
  | 2 => T * T - (q + 1) • 1
  | k + 3 => T * cycMat q T (k + 2) - q • cycMat q T (k + 1)

/-- **`p_{k+2} = c_{k+2} + p_k`.** -/
theorem heckeMat_add_two {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] (q : R)
    (T : Matrix ι ι R) (k : ℕ) : heckeMat q T (k + 2) = cycMat q T (k + 2) + heckeMat q T k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ =>
      simp only [heckeMat, cycMat, add_smul, one_smul]
      abel
    | 1, _ =>
      simp only [heckeMat, cycMat, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, add_smul, one_smul,
        Matrix.mul_add]
      abel
    | k + 2, ih =>
      have e : heckeMat q T (k + 2 + 2) = T * heckeMat q T (k + 3) - q • heckeMat q T (k + 2) := rfl
      have e2 : cycMat q T (k + 2 + 2) = T * cycMat q T (k + 3) - q • cycMat q T (k + 2) := rfl
      have e3 : heckeMat q T (k + 2) = T * heckeMat q T (k + 1) - q • heckeMat q T k := rfl
      have h1 : heckeMat q T (k + 3) = cycMat q T (k + 3) + heckeMat q T (k + 1) := ih (k + 1) (by omega)
      have h0 : heckeMat q T (k + 2) = cycMat q T (k + 2) + heckeMat q T k := ih k (by omega)
      have h0' : T * heckeMat q T (k + 1) - q • heckeMat q T k = cycMat q T (k + 2) + heckeMat q T k := by
        rw [← e3]; exact h0
      rw [e, e2, h1, h0, Matrix.mul_add, smul_add, ← h0']
      abel

/-- **The trace of `p_k` is `h·[k even]` up to the traces of the cyclic matrices.** -/
theorem abs_trace_heckeMat_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (T : Matrix ι ι ℝ) (k : ℕ) :
    |(heckeMat q T k).trace - (if Even k then (Fintype.card ι : ℝ) else 0)| ≤
      ∑ m ∈ Finset.Icc 1 k, |(cycMat q T m).trace| := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [heckeMat]
    | 1, _ => simp [heckeMat, cycMat]
    | k + 2, ih =>
      rw [heckeMat_add_two, Matrix.trace_add]
      have hev : Even (k + 2) ↔ Even k := by simp [Nat.even_add]
      have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 (k + 1) := Finset.Icc_subset_Icc le_rfl (by omega)
      have h1 := ih k (by omega)
      have h2 : ∑ m ∈ Finset.Icc 1 k, |(cycMat q T m).trace| ≤ ∑ m ∈ Finset.Icc 1 (k + 1), |(cycMat q T m).trace| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2)]
      have e : (if Even (k + 2) then (Fintype.card ι : ℝ) else 0) = if Even k then (Fintype.card ι : ℝ) else 0 := by
        simp only [hev]
      rw [e]
      calc |(cycMat q T (k + 2)).trace + (heckeMat q T k).trace - (if Even k then (Fintype.card ι : ℝ) else 0)|
          ≤ |(cycMat q T (k + 2)).trace| + |(heckeMat q T k).trace - (if Even k then (Fintype.card ι : ℝ) else 0)| := by
            rw [add_sub_assoc]
            exact abs_add_le _ _
        _ ≤ _ := by linarith

/-! ## Row bounds -/

/-- Every row of `M` has absolute sum at most `b`. -/
def RowAbsLe {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (b : ℝ) : Prop := ∀ x, ∑ y, |M x y| ≤ b

theorem rowAbs_one {ι : Type*} [Fintype ι] [DecidableEq ι] : RowAbsLe (1 : Matrix ι ι ℝ) 1 := by
  intro x
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [one_apply, Ne.symm hy]) (by simp)]
  simp

theorem rowAbs_mul {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {a b : ℝ} (hb : 0 ≤ b) (hA : RowAbsLe A a)
    (hB : RowAbsLe B b) : RowAbsLe (A * B) (a * b) := by
  intro x
  calc ∑ y, |(A * B) x y| = ∑ y, |∑ z, A x z * B z y| := by simp [Matrix.mul_apply]
    _ ≤ ∑ y, ∑ z, |A x z| * |B z y| :=
        Finset.sum_le_sum fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])
    _ = ∑ z, |A x z| * ∑ y, |B z y| := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ z, |A x z| * b := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hB z) (abs_nonneg _)
    _ = (∑ z, |A x z|) * b := by rw [Finset.sum_mul]
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hA x) hb

theorem rowAbs_sub {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {a b : ℝ} (hA : RowAbsLe A a) (hB : RowAbsLe B b) :
    RowAbsLe (A - B) (a + b) := by
  intro x
  calc ∑ y, |(A - B) x y| ≤ ∑ y, (|A x y| + |B x y|) :=
        Finset.sum_le_sum fun y _ => by rw [Matrix.sub_apply]; exact abs_sub _ _
    _ = ∑ y, |A x y| + ∑ y, |B x y| := Finset.sum_add_distrib
    _ ≤ a + b := add_le_add (hA x) (hB x)

theorem rowAbs_smul {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {a : ℝ} (c : ℝ) (hA : RowAbsLe A a) :
    RowAbsLe (c • A) (|c| * a) := by
  intro x
  simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hA x) (abs_nonneg c)

theorem rowAbs_mono {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {a b : ℝ} (hA : RowAbsLe A a) (h : a ≤ b) :
    RowAbsLe A b := fun x => (hA x).trans h

/-- **The rows of the cyclic matrices are bounded independently of the network**: for nonnegative counts with row sums
`q + 1` (`q ≥ 0`), every row of `c_m` has absolute sum at most `(2q + 2)^m`. -/
theorem rowAbs_cycMat_le {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : 0 ≤ q) (T : Matrix ι ι ℝ)
    (hT0 : ∀ x y, 0 ≤ T x y) (hT : ∀ x, ∑ y, T x y = q + 1) (m : ℕ) :
    RowAbsLe (cycMat q T m) ((2 * q + 2) ^ m) := by
  have hTr : RowAbsLe T (q + 1) := fun x => by
    rw [Finset.sum_congr rfl fun y _ => abs_of_nonneg (hT0 x y), hT x]
  have hs : 1 ≤ 2 * q + 2 := by linarith
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ =>
      show RowAbsLe 1 ((2 * q + 2) ^ 0)
      rw [pow_zero]
      exact rowAbs_one
    | 1, _ => exact rowAbs_mono hTr (by simp; linarith)
    | 2, _ =>
      have h := rowAbs_sub (rowAbs_mul (by linarith) hTr hTr) (rowAbs_smul (q + 1) (rowAbs_one (ι := ι)))
      refine rowAbs_mono h ?_
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    | k + 3, ih =>
      have h1 := ih (k + 2) (by omega)
      have h2 := ih (k + 1) (by omega)
      have h := rowAbs_sub (rowAbs_mul (by positivity) hTr h1) (rowAbs_smul q h2)
      refine rowAbs_mono h ?_
      rw [abs_of_nonneg hq]
      have hp : (2 * q + 2) ^ (k + 1) ≤ (2 * q + 2) ^ (k + 2) := pow_le_pow_right₀ hs (by omega)
      have e : (2 * q + 2) ^ (k + 3) = (2 * q + 2) * (2 * q + 2) ^ (k + 2) := by ring
      rw [e]
      have hpos : 0 ≤ (2 * q + 2) ^ (k + 1) := by positivity
      nlinarith

/-- **The trace is carried by the loops**: `|Tr M| ≤ #{x : M x x ≠ 0} · b` when the rows are bounded by `b`. -/
theorem abs_trace_le_loops {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {b : ℝ} (hM : RowAbsLe M b) :
    |M.trace| ≤ (Finset.univ.filter fun x => M x x ≠ 0).card * b := by
  have hd : ∀ x, |M x x| ≤ b := fun x =>
    (Finset.single_le_sum (fun y _ => abs_nonneg (M x y)) (Finset.mem_univ x)).trans (hM x)
  rw [Matrix.trace, ← Finset.sum_filter_ne_zero]
  calc |∑ x ∈ Finset.univ.filter fun x => M x x ≠ 0, M x x|
      ≤ ∑ x ∈ Finset.univ.filter fun x => M x x ≠ 0, |M x x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Finset.univ.filter fun x => M x x ≠ 0, b := Finset.sum_le_sum fun x _ => hd x
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The trace limit -/

theorem cntMat_nonneg {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (x y : ι) : 0 ≤ cntMat F x y :=
  Nat.cast_nonneg _

theorem cntMat_rowSum {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (x : ι) :
    ∑ y, cntMat F x y = (F.q : ℝ) + 1 := by
  unfold cntMat
  exact_mod_cast F.ward x

/-- **The trace limit from bounded loops.** If the number of classes tends to infinity and, for each `m ≥ 1`, eventually
at most `D_m` classes carry a loop of `c_m`, then `Tr p_k(count)/h → [k even]` for every `k`. -/
theorem trace_limit_of_loops {q : ℕ} {ι : ℕ → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (F : ∀ j, HalfStepFamily (ι j)) (hFq : ∀ j, (F j).q = q)
    (hcard : Tendsto (fun j => (Fintype.card (ι j) : ℝ)) atTop atTop)
    (hloop : ∀ m, 1 ≤ m → ∃ D : ℕ, ∀ᶠ j in atTop,
      (Finset.univ.filter fun x => cycMat (q : ℝ) (cntMat (F j)) m x x ≠ 0).card ≤ D) (k : ℕ) :
    Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * (heckeMat (q : ℝ) (cntMat (F j)) k).trace) atTop
      (𝓝 (if Even k then 1 else 0)) := by
  choose! D hD using hloop
  set s : ℝ := 2 * (q : ℝ) + 2
  set B : ℝ := ∑ m ∈ Finset.Icc 1 k, (D m : ℝ) * s ^ m
  have hev : ∀ᶠ j in atTop, ∀ m ∈ Finset.Icc 1 k,
      (Finset.univ.filter fun x => cycMat (q : ℝ) (cntMat (F j)) m x x ≠ 0).card ≤ D m :=
    (Finset.eventually_all _).2 fun m hm => hD m (Finset.mem_Icc.1 hm).1
  have hpos : ∀ᶠ j in atTop, (0 : ℝ) < Fintype.card (ι j) := hcard.eventually_gt_atTop 0
  have hbound : ∀ᶠ j in atTop,
      |(Fintype.card (ι j) : ℝ)⁻¹ * (heckeMat (q : ℝ) (cntMat (F j)) k).trace - (if Even k then 1 else 0)| ≤
        B * (Fintype.card (ι j) : ℝ)⁻¹ := by
    filter_upwards [hev, hpos] with j hj hj0
    have hh : (0 : ℝ) < (Fintype.card (ι j) : ℝ)⁻¹ := inv_pos.2 hj0
    have e : (Fintype.card (ι j) : ℝ)⁻¹ * (heckeMat (q : ℝ) (cntMat (F j)) k).trace - (if Even k then 1 else 0) =
        (Fintype.card (ι j) : ℝ)⁻¹ *
          ((heckeMat (q : ℝ) (cntMat (F j)) k).trace - (if Even k then (Fintype.card (ι j) : ℝ) else 0)) := by
      split_ifs
      · field_simp
      · simp
    rw [e, abs_mul, abs_of_pos hh, mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    refine (abs_trace_heckeMat_sub_le _ _ k).trans (Finset.sum_le_sum fun m hm => ?_)
    have hrow := rowAbs_cycMat_le (Nat.cast_nonneg q) (cntMat (F j)) (cntMat_nonneg (F j))
      (fun x => by rw [cntMat_rowSum, hFq]) m
    refine (abs_trace_le_loops hrow).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj m hm) (by positivity)
  have hzero : Tendsto (fun j => B * (Fintype.card (ι j) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (hcard.inv_tendsto_atTop).const_mul B
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hzero)
  filter_upwards [hbound] with j hj
  rw [Real.norm_eq_abs]
  exact hj

/-- **Serre's moments from bounded loops**, for Ramanujan networks of degree `q ≥ 2`. -/
theorem serreMoments_of_loops {q : ℕ} (hq : 2 ≤ q) (ι : ℕ → Type) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (F : ∀ j, HalfStepFamily (ι j)) (hFq : ∀ j, (F j).q = q) (hFR : ∀ j, (F j).Ramanujan)
    (hcard : Tendsto (fun j => (Fintype.card (ι j) : ℝ)) atTop atTop)
    (hloop : ∀ m, 1 ≤ m → ∃ D : ℕ, ∀ᶠ j in atTop,
      (Finset.univ.filter fun x => cycMat (q : ℝ) (cntMat (F j)) m x x ≠ 0).card ≤ D) :
    SerreMoments q :=
  serreMoments_of_trace hq ι F hFq hFR (trace_limit_of_loops F hFq hcard hloop)

end RH.PastExtremal

#print axioms RH.PastExtremal.heckeMat_add_two
#print axioms RH.PastExtremal.abs_trace_heckeMat_sub_le
#print axioms RH.PastExtremal.rowAbs_cycMat_le
#print axioms RH.PastExtremal.trace_limit_of_loops
#print axioms RH.PastExtremal.serreMoments_of_loops
