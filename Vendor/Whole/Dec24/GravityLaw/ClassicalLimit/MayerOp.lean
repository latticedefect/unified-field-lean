import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.CompTrace
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Branches
import Vendor.Whole.Dec22.HartnollAdelic.GaussMeasure

/-!
# Mayer's transfer operator is a nuclear operator on the disc

`mayerOp s` is the operator on `W` (the functions on the disc `|z − 1| ≤ 3/2` with absolutely summable Taylor coefficients)
that is `RH.BilliardBound.mayer s`:

* `fn_mayerOp`: `fn (mayerOp s a) z = mayer s (fn a) z` on the disc, for `Re s > ½`.
* `mayerOp_nuclear`: it is nuclear.
* `rowBound_mayerOp`: its matrix has rows bounded by a geometric series, so `Det (mayerOp s)` and `Det (−mayerOp s)` are
  limits of finite determinants.

On the proof path: these are the two determinants of Mayer's identity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology Real
open Filter Metric Set RH.BilliardBound

/-- The closed disc `|z − 1| ≤ 3/2`. -/
def disc : Set ℂ := closedBall 1 (3 / 2)

/-- The point `1 + (3/2) t`. -/
def zt (t : ℂ) : ℂ := 1 + 3 / 2 * t

/-- The coordinate `⅔ (z − 1)`. -/
def tz (z : ℂ) : ℂ := 2 / 3 * (z - 1)

theorem zt_tz (z : ℂ) : zt (tz z) = z := by simp only [zt, tz]; ring
theorem tz_zt (t : ℂ) : tz (zt t) = t := by simp only [zt, tz]; ring

theorem norm_tz (z : ℂ) : ‖tz z‖ = 2 / 3 * ‖z - 1‖ := by
  rw [tz, norm_mul]; norm_num

theorem norm_tz_le {z : ℂ} (hz : z ∈ disc) : ‖tz z‖ ≤ 1 := by
  rw [norm_tz]
  have : ‖z - 1‖ ≤ 3 / 2 := by simpa [disc, dist_eq_norm] using hz
  linarith

/-- **The function of `a ∈ W`** : `∑ aⱼ (⅔(z − 1))ʲ`. -/
def fn (a : W) (z : ℂ) : ℂ := ∑' j, a j * tz z ^ j

theorem fn_eq_pt (a : W) {z : ℂ} (hz : ‖tz z‖ ≤ 1) : fn a z = pt (tz z) hz a := rfl

theorem zt_re {t : ℂ} {r : ℝ} (ht : ‖t‖ ≤ r) : 1 - 3 / 2 * r ≤ (zt t).re := by
  have := (abs_le.1 ((Complex.abs_re_le_norm t).trans ht)).1
  have e : (zt t).re = 1 + 3 / 2 * t.re := by
    simp [zt, Complex.mul_re]
  rw [e]; linarith

theorem zt_mem_halfPl {t : ℂ} (ht : ‖t‖ < 4 / 3) : zt t ∈ halfPl := by
  have h1 := (abs_lt.1 ((Complex.abs_re_le_norm t).trans_lt ht)).1
  have := zt_re (le_refl ‖t‖)
  show -1 < (zt t).re
  linarith

/-- The weight in the coordinate `t`. -/
def gphi (s : ℂ) (l : List ℕ) (t : ℂ) : ℂ := phi s l (zt t)

/-- The map in the coordinate `t`. -/
def gtau (l : List ℕ) (t : ℂ) : ℂ := tz (psi l (zt t))

theorem mapsTo_zt : MapsTo zt (ball 0 (4 / 3)) halfPl := fun t ht => zt_mem_halfPl (by simpa using ht)

theorem differentiable_zt : Differentiable ℂ zt := by unfold zt; fun_prop

theorem differentiableOn_gphi (s : ℂ) (l : List ℕ) : DifferentiableOn ℂ (gphi s l) (ball 0 (4 / 3)) :=
  (differentiableOn_phi s l).comp differentiable_zt.differentiableOn mapsTo_zt

theorem differentiableOn_gtau (l : List ℕ) : DifferentiableOn ℂ (gtau l) (ball 0 (4 / 3)) := by
  have h := (differentiableOn_psi l).comp differentiable_zt.differentiableOn mapsTo_zt
  exact (h.sub_const 1).const_mul _

theorem norm_gtau_le {l : List ℕ} (hl : l ≠ []) {t : ℂ} (ht : ‖t‖ ≤ 1) : ‖gtau l t‖ ≤ 2 / 3 := by
  rw [gtau, norm_tz]
  have := norm_psi_sub_one_le hl (z := zt t) (by linarith [zt_re ht])
  linarith

/-! ## One branch -/

/-- The bound of the weight of the branch `m` on the disc of radius `14/9`. -/
def brC (s : ℂ) (m : ℕ) : ℝ := Real.exp (2 * π * |s.im|) * (4 / 9 * (m + 1)) ^ (-(2 * s.re))

theorem brC_nonneg (s : ℂ) (m : ℕ) : 0 ≤ brC s m := by unfold brC; positivity

theorem norm_letter_ge {t : ℂ} (ht : ‖t‖ ≤ 28 / 27) (m : ℕ) : 4 / 9 * ((m : ℝ) + 1) ≤ (zt t + (m + 1)).re := by
  have := zt_re ht
  simp
  linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

theorem norm_gphi_le {s : ℂ} (hs : 0 < s.re) (m : ℕ) {t : ℂ} (ht : ‖t‖ ≤ 28 / 27) : ‖gphi s [m] t‖ ≤ brC s m := by
  have h1 := norm_letter_ge ht m
  have h2 : (0 : ℝ) < 4 / 9 * (m + 1) := by positivity
  have h3 : zt t + ((m : ℂ) + 1) ≠ 0 := fun h => by rw [h] at h1; simp at h1; linarith
  simp only [gphi, phi, mul_one]
  rw [Complex.norm_cpow_of_ne_zero h3, div_eq_mul_inv, ← Real.exp_neg, mul_comm, brC]
  have e1 : (-(2 * s)).re = -(2 * s.re) := by simp
  have e2 : (-(2 * s)).im = -(2 * s.im) := by simp
  rw [e1, e2]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (by positivity) (by positivity)
  · have h4 := Complex.abs_arg_le_pi (zt t + (m + 1))
    calc -((zt t + (m + 1)).arg * -(2 * s.im)) = 2 * ((zt t + (m + 1)).arg * s.im) := by ring
      _ ≤ 2 * (|(zt t + (m + 1)).arg| * |s.im|) := by rw [← abs_mul]; linarith [le_abs_self ((zt t + (m + 1)).arg * s.im)]
      _ ≤ 2 * (π * |s.im|) := by gcongr
      _ = 2 * π * |s.im| := by ring
  · exact Real.rpow_le_rpow_of_nonpos h2 (h1.trans (Complex.re_le_norm _)) (by linarith)

theorem norm_gtau_le' (m : ℕ) {t : ℂ} (ht : ‖t‖ ≤ 28 / 27) : ‖gtau [m] t‖ ≤ 5 / 6 := by
  have h1 := norm_letter_ge ht m
  have h1' : 4 / 9 ≤ (zt t + (m + 1)).re := by nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  simp only [gtau, psi]
  rw [norm_tz]
  set w := zt t + ((m : ℂ) + 1)
  have h0 : w ≠ 0 := fun h => by rw [h] at h1'; simp at h1'; linarith
  have e : w⁻¹ - 1 = (1 - w) / w := by field_simp
  have h2 : ‖w⁻¹ - 1‖ ≤ 5 / 4 := by
    rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 h0), ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  linarith

/-- The matrix of the branch `m`. -/
def arr (s : ℂ) (m i k : ℕ) : ℂ := taylor (fun t => gphi s [m] t * gtau [m] t ^ k) i

theorem norm_arr_le {s : ℂ} (hs : 0 < s.re) (m i k : ℕ) :
    ‖arr s m i k‖ ≤ brC s m * (5 / 6) ^ k * (27 / 28) ^ i := by
  have h := norm_taylor_le (r := 4 / 3) (ρ := 28 / 27) (M := brC s m * (5 / 6) ^ k)
    ((differentiableOn_gphi s [m]).mul ((differentiableOn_gtau [m]).pow k)) (by norm_num) (by norm_num) (fun t ht => ?_) i
  · have e : ((28 : ℝ) / 27)⁻¹ = 27 / 28 := by norm_num
    rw [e] at h
    exact h
  · show ‖gphi s [m] t * gtau [m] t ^ k‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_mul (norm_gphi_le hs m ht.le) (pow_le_pow_left₀ (norm_nonneg _) (norm_gtau_le' m ht.le) k) (by positivity)
      (brC_nonneg s m)

theorem hasSum_geo : HasSum (fun i : ℕ => ((27 : ℝ) / 28) ^ i) 28 := by
  have := hasSum_geometric_of_lt_one (r := (27 : ℝ) / 28) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

theorem hasSum_geo' : HasSum (fun i : ℕ => ((5 : ℝ) / 6) ^ i) 6 := by
  have := hasSum_geometric_of_lt_one (r := (5 : ℝ) / 6) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

theorem summable_arr {s : ℂ} (hs : 0 < s.re) (m k : ℕ) : Summable fun i => ‖arr s m i k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_arr_le hs m i k) (hasSum_geo.summable.mul_left _)

/-- The `k`-th column of the branch `m`. -/
def brCol {s : ℂ} (hs : 0 < s.re) (m k : ℕ) : W := mkW (fun i => arr s m i k) (summable_arr hs m k)

theorem norm_brCol_le {s : ℂ} (hs : 0 < s.re) (m k : ℕ) : ‖brCol hs m k‖ ≤ 28 * brC s m := by
  rw [norm_W]
  have h1 : ∑' i, ‖brCol hs m k i‖ ≤ brC s m * (5 / 6) ^ k * 28 := by
    rw [← (hasSum_geo.mul_left (brC s m * (5 / 6) ^ k)).tsum_eq]
    exact (summable_arr hs m k).tsum_le_tsum (fun i => norm_arr_le hs m i k) (hasSum_geo.summable.mul_left _)
  have h2 : ((5 : ℝ) / 6) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [brC_nonneg s m]

/-- **The branch operator** `f ↦ (z + m + 1)^{−2s} f(1/(z + m + 1))` on `W`, for `Re s > 0` (zero otherwise). -/
def branch (s : ℂ) (m : ℕ) : W →L[ℂ] W :=
  if hs : 0 < s.re then ofCol (brCol hs m) (28 * brC s m) (norm_brCol_le hs m) else 0

theorem norm_branch_le (s : ℂ) (m : ℕ) : ‖branch s m‖ ≤ 28 * brC s m := by
  unfold branch
  split_ifs with hs
  · exact norm_ofCol_le _ _ _
  · simpa using brC_nonneg s m

theorem entry_branch {s : ℂ} (hs : 0 < s.re) (m i k : ℕ) : entry (branch s m) i k = arr s m i k := by
  rw [entry, branch, dif_pos hs, ofCol_e]; rfl

theorem rowBound_branch {s : ℂ} (hs : 0 < s.re) (m : ℕ) :
    RowBound (entry (branch s m)) fun i => brC s m * 6 * (27 / 28) ^ i := by
  have h1 : ∀ i, HasSum (fun k : ℕ => brC s m * (5 / 6) ^ k * (27 / 28) ^ i) (brC s m * 6 * (27 / 28) ^ i) := fun i =>
    (hasSum_geo'.mul_left _).mul_right _
  have h2 : ∀ i, Summable fun k => ‖entry (branch s m) i k‖ := fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by rw [entry_branch hs]; exact norm_arr_le hs m i k)
      (h1 i).summable
  refine ⟨h2, fun i => ?_, hasSum_geo.summable.mul_left _⟩
  rw [← (h1 i).tsum_eq]
  exact (h2 i).tsum_le_tsum (fun k => by rw [entry_branch hs]; exact norm_arr_le hs m i k) (h1 i).summable

/-- The branch acts on the basis. -/
theorem pt_branch_e {s : ℂ} (hs : 0 < s.re) (m k : ℕ) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    pt t ht (branch s m (e k)) = gphi s [m] t * gtau [m] t ^ k := by
  have h1 := hasSum_taylor (r := 4 / 3) ((differentiableOn_gphi s [m]).mul ((differentiableOn_gtau [m]).pow k))
    (t := t) (by linarith)
  rw [pt_apply]
  refine Eq.trans (tsum_congr fun j => ?_) h1.tsum_eq
  have := entry_branch hs m j k
  rw [entry] at this
  rw [this]; rfl

/-- `T` acts on the disc as the weighted composition along the word `l`. -/
def Acts (s : ℂ) (T : W →L[ℂ] W) (l : List ℕ) : Prop :=
  ∀ (a : W) (z : ℂ), z ∈ disc → fn (T a) z = phi s l z * fn a (psi l z)

theorem disc_re {z : ℂ} (hz : z ∈ disc) : -(1 / 2) ≤ z.re := by
  have := re_ge_of_norm_sub_one_le (z := z) (r := 3 / 2) (by simpa [disc, dist_eq_norm] using hz)
  linarith

theorem psi_mem_disc {l : List ℕ} {z : ℂ} (hz : z ∈ disc) : psi l z ∈ disc := by
  rcases eq_or_ne l [] with rfl | hl
  · exact hz
  · have := norm_psi_sub_one_le hl (disc_re hz)
    simp only [disc, mem_closedBall, dist_eq_norm]
    linarith

theorem acts_branch {s : ℂ} (hs : 0 < s.re) (m : ℕ) : Acts s (branch s m) [m] := by
  intro a z hz
  have ht := norm_tz_le hz
  have ht2 := norm_tz_le (psi_mem_disc (l := [m]) hz)
  rw [fn_eq_pt _ ht, fn_eq_pt _ ht2]
  have h1 := (((pt (tz z) ht).comp (branch s m)).hasSum (hasSum_e a)).tsum_eq
  have h2 : pt (tz z) ht (branch s m a) = ((pt (tz z) ht).comp (branch s m)) a := rfl
  rw [h2, ← h1, pt_apply, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h3 := pt_branch_e hs m k ht
  rw [map_smul, smul_eq_mul]
  show a k * pt (tz z) ht (branch s m (e k)) = _
  rw [h3, gphi, gtau, zt_tz]
  ring

/-- The operator of a word: the product of its branches. -/
def wordOp (s : ℂ) (l : List ℕ) : W →L[ℂ] W := (l.map (branch s)).prod

theorem acts_wordOp {s : ℂ} (hs : 0 < s.re) (l : List ℕ) : Acts s (wordOp s l) l := by
  induction l with
  | nil => intro a z _; simp [wordOp, phi, psi]
  | cons m l ih =>
    intro a z hz
    have h1 : wordOp s (m :: l) a = branch s m (wordOp s l a) := by simp [wordOp]
    rw [h1, acts_branch hs m _ z hz, ih a _ (psi_mem_disc hz)]
    simp only [phi, psi]
    ring

/-! ## Mayer's operator -/

theorem summable_brC {s : ℂ} (hs : 1 / 2 < s.re) : Summable (brC s) := by
  have h1 : Summable fun m : ℕ => ((m : ℝ) + 1) ^ (-(2 * s.re)) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -(2 * s.re) < -1))
    exact_mod_cast this
  refine (h1.mul_left (Real.exp (2 * π * |s.im|) * (4 / 9) ^ (-(2 * s.re)))).congr fun m => ?_
  rw [brC, Real.mul_rpow (by norm_num) (by positivity)]
  ring

theorem summable_norm_branch {s : ℂ} (hs : 1 / 2 < s.re) : Summable fun m => ‖branch s m‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_branch_le s) ((summable_brC hs).mul_left 28)

/-- **Mayer's transfer operator on `W`**: the sum of the branches. -/
def mayerOp (s : ℂ) : W →L[ℂ] W := ∑' m, branch s m

theorem hasSum_branch {s : ℂ} (hs : 1 / 2 < s.re) : HasSum (branch s) (mayerOp s) :=
  (summable_norm_branch hs).of_norm.hasSum

/-- **It is the tree's `mayer s`** on the functions on the disc. -/
theorem fn_mayerOp {s : ℂ} (hs : 1 / 2 < s.re) (a : W) {z : ℂ} (hz : z ∈ disc) :
    fn (mayerOp s a) z = mayer s (fn a) z := by
  have ht := norm_tz_le hz
  rw [fn_eq_pt _ ht]
  have h1 := ((ContinuousLinearMap.apply ℂ W a).hasSum (hasSum_branch hs))
  have h2 := (pt (tz z) ht).hasSum h1
  rw [show pt (tz z) ht (mayerOp s a) = pt (tz z) ht (ContinuousLinearMap.apply ℂ W a (mayerOp s)) from rfl, ← h2.tsum_eq,
    mayer]
  refine tsum_congr fun m => ?_
  have h3 := acts_branch (by linarith : 0 < s.re) m a z hz
  rw [fn_eq_pt _ ht] at h3
  simpa [phi, psi] using h3

theorem hasSum_entry {s : ℂ} (hs : 1 / 2 < s.re) (i k : ℕ) : HasSum (fun m => arr s m i k) (entry (mayerOp s) i k) := by
  have h1 := ((ev i).comp (ContinuousLinearMap.apply ℂ W (e k))).hasSum (hasSum_branch hs)
  refine h1.congr_fun fun m => ?_
  exact (entry_branch (by linarith) m i k).symm

/-- The matrix of Mayer's operator decays geometrically along rows and columns. -/
theorem norm_entry_mayerOp_le {s : ℂ} (hs : 1 / 2 < s.re) (i k : ℕ) :
    ‖entry (mayerOp s) i k‖ ≤ (∑' m, brC s m) * (5 / 6) ^ k * (27 / 28) ^ i := by
  rw [← (hasSum_entry hs i k).tsum_eq]
  exact tsum_of_norm_bounded (((summable_brC hs).hasSum.mul_right _).mul_right _) fun m => norm_arr_le (by linarith) m i k

theorem rowBound_of_geo {A : ℕ → ℕ → ℂ} {C : ℝ} (h : ∀ i k, ‖A i k‖ ≤ C * (5 / 6) ^ k * (27 / 28) ^ i) :
    RowBound A fun i => C * 6 * (27 / 28) ^ i := by
  have h1 : ∀ i, HasSum (fun k : ℕ => C * (5 / 6) ^ k * (27 / 28) ^ i) (C * 6 * (27 / 28) ^ i) := fun i =>
    (hasSum_geo'.mul_left _).mul_right _
  have h2 : ∀ i, Summable fun k => ‖A i k‖ := fun i =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h i) (h1 i).summable
  refine ⟨h2, fun i => ?_, hasSum_geo.summable.mul_left _⟩
  rw [← (h1 i).tsum_eq]
  exact (h2 i).tsum_le_tsum (h i) (h1 i).summable

theorem rowBound_mayerOp {s : ℂ} (hs : 1 / 2 < s.re) :
    RowBound (entry (mayerOp s)) fun i => (∑' m, brC s m) * 6 * (27 / 28) ^ i :=
  rowBound_of_geo (norm_entry_mayerOp_le hs)

/-- **Mayer's operator is nuclear** for `Re s > ½`. -/
theorem mayerOp_nuclear {s : ℂ} (hs : 1 / 2 < s.re) : IsNuclear (mayerOp s) := isNuclear_of_rowBound (rowBound_mayerOp hs)

end RH.GravityLaw.ClassicalLimit
