import Vendor.Whole.Dec31.BetterGauge.Colour
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The two sums: a value of a field against the squares of its differences

Section 4 of `BETTER_GAUGE.md` needs the variances of a link and of the frame in the better gauge. As inequalities, for an imaginary field `f` on the twisted box with `l ≤ t, a`:

* **`value_dif`**: `|f(x)|² ≤ C ∑_μ ∑_y |T_μ f − f|²`: one number `C` for every box. In the tree gauge the constant grows like `m²`.
* **`value_lap`**: `|f(x)| ≤ C (1 + log 4 l²) (∑_y |Lap f|²)^{1/2}`.

The walk here is the product `P` of the four lazy steps, one in each direction. `n ≤ 4 l²` steps of it carry the squares of a field to its largest value with the factor `(121/(n+1))²` (`sup_l2`): a factor `11/√(n+1)` for each direction, from the line (`line_le`): on a circle the largest value
squared is at most the mean square and twice the field times its change.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.BetterGauge

open Real StatementsV3 RH.TwistedTorus Finset
open scoped Quaternion

/-! ## A line -/

section line

variable {s : ℕ} [NeZero s]

/-- On a circle two values differ by at most the sum of all the changes. -/
theorem circle_le (u : Fin s → ℝ) (i j : Fin s) : u i - u j ≤ 2 * ∑ k, |u (finRotate s k) - u k| := by
  have key : ∀ n : ℕ, n ≤ s → ∀ i : Fin s, |u ((finRotate s)^[n] i) - u i| ≤ ∑ p ∈ range n, |u (finRotate s ((finRotate s)^[p] i)) - u ((finRotate s)^[p] i)| := fun n => by
    induction n with
    | zero => intro _ i; simp
    | succ n ih =>
      intro hn i
      rw [sum_range_succ, Function.iterate_succ_apply']
      have h1 := ih (by omega) i
      have h2 := abs_sub_le (u (finRotate s ((finRotate s)^[n] i))) (u ((finRotate s)^[n] i)) (u i)
      linarith
  have h0 : ∀ i : Fin s, |u i - u 0| ≤ ∑ k, |u (finRotate s k) - u k| := fun i => by
    have h1 := key i i.2.le 0
    rw [rot_iter] at h1
    refine h1.trans ?_
    have hinj : Set.InjOn (fun p => (finRotate s)^[p] (0 : Fin s)) (range (i : ℕ)) := fun p hp q hq h => by
      have hp' : p < s := (mem_range.1 hp).trans i.2
      have hq' : q < s := (mem_range.1 hq).trans i.2
      have e1 := rot_iter (⟨p, hp'⟩ : Fin s)
      have e2 := rot_iter (⟨q, hq'⟩ : Fin s)
      simp only at h e1 e2
      rw [e1, e2] at h
      exact congrArg Fin.val h
    rw [← sum_image (f := fun k => |u (finRotate s k) - u k|) hinj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  have h1 := (abs_le.1 (h0 i)).2
  have h2 := (abs_le.1 (h0 j)).1
  linarith

/-- A step of a function on a finite set, with signs, as an isometry of the sums of squares. -/
def iso {X : Type} [Fintype X] (ρ : Equiv.Perm X) (σ : X → ℝ) (hσ : ∀ i, σ i * σ i = 1) : EuclideanSpace ℝ X ≃ₗᵢ[ℝ] EuclideanSpace ℝ X where
  toFun f := WithLp.toLp 2 fun i => σ i * f (ρ i)
  invFun f := WithLp.toLp 2 fun i => σ (ρ.symm i) * f (ρ.symm i)
  map_add' f g := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp; ring
  left_inv f := by ext i; simp only [Equiv.apply_symm_apply]; rw [← mul_assoc, hσ, one_mul]
  right_inv f := by ext i; simp only [Equiv.symm_apply_apply]; rw [← mul_assoc, hσ, one_mul]
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    show ∑ i, ‖σ i * f (ρ i)‖ ^ 2 = _
    rw [← Equiv.sum_comp ρ fun i => ‖f i‖ ^ 2]
    refine sum_congr rfl fun i _ => ?_
    rw [norm_mul, mul_pow, Real.norm_eq_abs (σ i), sq_abs, sq, hσ, one_mul]

/-- **The largest value on a line** against the squares and the changes. -/
theorem line_le (σ : Fin s → ℝ) (hσ : ∀ i, σ i * σ i = 1) (f : EuclideanSpace ℝ (Fin s)) (i : Fin s) : f i ^ 2 ≤ 1 / s * ‖f‖ ^ 2 + 4 * (‖f - iso (finRotate s) σ hσ f‖ * ‖f‖) := by
  set g := iso (finRotate s) σ hσ f with hg
  have hgi : ∀ k, g k = σ k * f (finRotate s k) := fun k => rfl
  have h1 : ∑ k, |f (finRotate s k) ^ 2 - f k ^ 2| ≤ 2 * (‖f - g‖ * ‖f‖) := by
    have e : ∀ k, |f (finRotate s k) ^ 2 - f k ^ 2| = |(f - g) k| * |(f + g) k| := fun k => by
      have a1 : f (finRotate s k) ^ 2 = g k ^ 2 := by rw [hgi, mul_pow, sq (σ k), hσ, one_mul]
      rw [a1, ← abs_mul, abs_sub_comm]
      congr 1
      show f k ^ 2 - g k ^ 2 = (f k - g k) * (f k + g k); ring
    simp only [e]
    have h2 : ∑ k, |(f - g) k| * |(f + g) k| ≤ ‖f - g‖ * ‖f + g‖ := by
      have := sum_mul_le_sqrt_mul_sqrt univ (fun k => |(f - g) k|) fun k => |(f + g) k|
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simpa only [sq_abs, Real.norm_eq_abs] using this
    have h3 : ‖f + g‖ ≤ 2 * ‖f‖ := (norm_add_le _ _).trans (by rw [hg, LinearIsometryEquiv.norm_map]; linarith)
    calc _ ≤ ‖f - g‖ * (2 * ‖f‖) := h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      _ = _ := by ring
  have h4 : ∀ j, f i ^ 2 ≤ f j ^ 2 + 4 * (‖f - g‖ * ‖f‖) := fun j => by have := circle_le (fun k => f k ^ 2) i j; linarith
  have h5 := sum_le_sum fun j (_ : j ∈ univ) => h4 j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have h6 : ‖f‖ ^ 2 = ∑ j, f j ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [h6, div_mul_eq_mul_div, one_mul, ← sub_le_iff_le_add, le_div_iff₀ hs]
  linarith

end line

/-! ## From one space to another -/

section carry

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A linear map that carries the steps carries the lazy walk. -/
theorem carry_lz {u v : V →L[ℝ] V} {u' v' : W →L[ℝ] W} (R : V →ₗ[ℝ] W) (hu : ∀ g, R (u g) = u' (R g)) (hv : ∀ g, R (v g) = v' (R g)) (n : ℕ) (g : V) :
    R ((lz u v ^ n) g) = (lz u' v' ^ n) (R g) := by
  have h1 : ∀ g, R (half u g) = half u' (R g) := fun g => by
    show R ((1 / 2 : ℝ) • (g + u g)) = (1 / 2 : ℝ) • (R g + u' (R g))
    rw [map_smul, map_add, hu]
  have h2 : ∀ g, R (lz u v g) = lz u' v' (R g) := fun g => by
    show R (v ((half u ^ 2) g)) = v' ((half u' ^ 2) (R g))
    rw [hv, pow_two, pow_two]
    show v' (R (half u (half u g))) = v' (half u' (half u' (R g)))
    rw [h1, h1]
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    show R ((lz u v ^ n) (lz u v g)) = (lz u' v' ^ n) (lz u' v' (R g))
    rw [ih, h2]

variable [Nontrivial W] (U : W ≃ₗᵢ[ℝ] W)

/-- An isometry and its inverse, as bounded maps. -/
def fw : W →L[ℝ] W := (U : W →L[ℝ] W)
def bw' : W →L[ℝ] W := (U.symm : W →L[ℝ] W)

theorem fw_le : ‖fw U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by rw [one_mul]; exact (U.norm_map g).le
theorem bw_le : ‖bw' U‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by rw [one_mul]; exact (U.symm.norm_map g).le
theorem bw_fw : bw' U * fw U = 1 := ContinuousLinearMap.ext fun g => U.symm_apply_apply g
theorem fw_bw : fw U * bw' U = 1 := ContinuousLinearMap.ext fun g => U.apply_symm_apply g

theorem walk_le (n : ℕ) (g : W) : ‖(lz (fw U) (bw' U) ^ n) g‖ ≤ ‖g‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one' (lz_le (fw_le U) (bw_le U)) n))

theorem walk_dif (n : ℕ) (g : W) : ‖(lz (fw U) (bw' U) ^ n) g - U ((lz (fw U) (bw' U) ^ n) g)‖ ≤ 2 / √(n + 1) * ‖g‖ :=
  (ContinuousLinearMap.le_opNorm ((1 - fw U) * lz (fw U) (bw' U) ^ n) g).trans (mul_le_mul_of_nonneg_right (dif_lz (fw_le U) (bw_le U) (bw_fw U) (fw_bw U) n) (norm_nonneg _))

end carry

/-! ## The walk along one direction of the box -/

section fibre

variable {t a l : ℕ}

/-- **`n` lazy steps along a line of the box** carry its squares to its largest value. -/
theorem fibre_le {s : ℕ} [NeZero s] {c μ : Fin 4} (ι : Fin s → BX t a l) (hι : ∀ i, shf t a l μ (ι i) = ι (finRotate s i)) {n : ℕ} (hn : √((n : ℝ) + 1) ≤ 3 * s) (g : BX t a l → ℝ) (i : Fin s) :
    ((lz (stp c μ) (bck c μ) ^ n) g (ι i)) ^ 2 ≤ 11 / √(n + 1) * ∑ j, g (ι j) ^ 2 := by
  have hσ : ∀ i, eps c μ (ι i) * eps c μ (ι i) = 1 := fun i => eps_sq _ _ _
  set U := iso (finRotate s) (fun i => eps c μ (ι i)) hσ with hU
  let R : (BX t a l → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) :=
    { toFun := fun g => WithLp.toLp 2 fun i => g (ι i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hu : ∀ g, R (stp c μ g) = fw U (R g) := fun g => by
    ext i
    show eps c μ (ι i) * g (shf t a l μ (ι i)) = eps c μ (ι i) * g (ι (finRotate s i))
    rw [hι]
  have hv : ∀ g, R (bck c μ g) = bw' U (R g) := fun g => by
    ext i
    have e : (shf t a l μ).symm (ι i) = ι ((finRotate s).symm i) := by rw [Equiv.symm_apply_eq, hι, Equiv.apply_symm_apply]
    show eps c μ ((shf t a l μ).symm (ι i)) * g ((shf t a l μ).symm (ι i)) = eps c μ (ι ((finRotate s).symm i)) * g (ι ((finRotate s).symm i))
    rw [e]
  have hne : Nontrivial (EuclideanSpace ℝ (Fin s)) := by
    have : Nonempty (Fin s) := ⟨0⟩
    infer_instance
  have h1 := line_le (fun i => eps c μ (ι i)) hσ (R ((lz (stp c μ) (bck c μ) ^ n) g)) i
  rw [carry_lz R hu hv] at h1
  have h2 := walk_le U n (R g)
  have h3 := walk_dif U n (R g)
  set y := (lz (fw U) (bw' U) ^ n) (R g)
  have h4 : ‖R g‖ ^ 2 = ∑ j, g (ι j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  have hy : y i = (lz (stp c μ) (bck c μ) ^ n) g (ι i) := (congrArg (fun z : EuclideanSpace ℝ (Fin s) => z i) (carry_lz R hu hv n g)).symm
  rw [← hy, ← h4]
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hq : 0 < √((n : ℝ) + 1) := sqrt_pos.2 (by positivity)
  have h5 : 1 / (s : ℝ) ≤ 3 / √((n : ℝ) + 1) := by rw [div_le_div_iff₀ hs hq]; linarith
  have h6 : ‖y‖ ^ 2 ≤ ‖R g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h7 : ‖y - U y‖ * ‖y‖ ≤ 2 / √((n : ℝ) + 1) * ‖R g‖ * ‖R g‖ := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
  calc y i ^ 2 ≤ 1 / s * ‖y‖ ^ 2 + 4 * (‖y - U y‖ * ‖y‖) := h1
    _ ≤ 3 / √((n : ℝ) + 1) * ‖R g‖ ^ 2 + 4 * (2 / √((n : ℝ) + 1) * ‖R g‖ * ‖R g‖) := add_le_add (mul_le_mul h5 h6 (by positivity) (by positivity)) (by linarith)
    _ = _ := by ring

end fibre

/-! ## The product walk -/

section product

variable {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l]

/-- The lazy step of the colour `c` along `μ`. -/
def Lz (c μ : Fin 4) : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) := lz (stp c μ) (bck c μ)

/-- The walk that takes a lazy step in each direction. -/
def Pw (c : Fin 4) : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) := Lz c 0 * Lz c 1 * Lz c 2 * Lz c 3

theorem Lz_comm (c μ ν : Fin 4) : Commute (Lz (t := t) (a := a) (l := l) c μ) (Lz c ν) := by
  have h := steps (t := t) (a := a) (l := l) c
  refine h.lz_comm ν ?_ ?_
  · exact (h.lz_comm μ (h.comm ν μ) (h.commv ν μ)).symm
  · exact (h.lz_comm μ (h.commv μ ν).symm (h.commvv ν μ)).symm

theorem Pw_pow (c : Fin 4) (n : ℕ) : Pw (t := t) (a := a) (l := l) c ^ n = Lz c 0 ^ n * Lz c 1 ^ n * Lz c 2 ^ n * Lz c 3 ^ n := by
  unfold Pw
  rw [(((Lz_comm c 0 3).mul_left (Lz_comm c 1 3)).mul_left (Lz_comm c 2 3)).mul_pow, ((Lz_comm c 0 2).mul_left (Lz_comm c 1 2)).mul_pow, (Lz_comm c 0 1).mul_pow]

/-- **`n ≤ 4 l²` steps of the walk carry the squares of a field to its largest value**, with the factor `(121/(n+1))²`. -/
theorem sup_l2 (hlt : l ≤ t) (hla : l ≤ a) (c : Fin 4) {n : ℕ} (hn : n ≤ 4 * l ^ 2) (g : BX t a l → ℝ) (x : BX t a l) : ((Pw c ^ n) g x) ^ 2 ≤ (121 / (n + 1)) ^ 2 * ∑ y, g y ^ 2 := by
  have hq : 0 < √((n : ℝ) + 1) := sqrt_pos.2 (by positivity)
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  have key : ∀ s : ℕ, l ≤ s → √((n : ℝ) + 1) ≤ 3 * s := fun s hs => by
    have h1 : (n : ℝ) ≤ 4 * l ^ 2 := by exact_mod_cast hn
    have h2 : (l : ℝ) ≤ s := by exact_mod_cast hs
    refine (sqrt_le_left (by positivity)).2 ?_
    nlinarith
  set κ := 11 / √((n : ℝ) + 1) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ4 : κ * (κ * (κ * κ)) = (121 / ((n : ℝ) + 1)) ^ 2 := by
    have : κ * κ = 121 / ((n : ℝ) + 1) := by rw [hκ, div_mul_div_comm, mul_self_sqrt (by positivity)]; norm_num
    rw [← this]; ring
  obtain ⟨x0, x1, x2, x3⟩ := x
  rw [Pw_pow]
  set g3 := (Lz c 3 ^ n) g with hg3
  set g2 := (Lz c 2 ^ n) g3 with hg2
  set g1 := (Lz c 1 ^ n) g2 with hg1
  have e : (Lz c 0 ^ n * Lz c 1 ^ n * Lz c 2 ^ n * Lz c 3 ^ n : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) g = (Lz c 0 ^ n) g1 := rfl
  rw [e]
  have s0 := fibre_le (c := c) (μ := 0) (fun i : Fin t => ((i, x1, x2, x3) : BX t a l)) (fun _ => rfl) (key t hlt) g1 x0
  have s1 : ∀ y0, g1 (y0, x1, x2, x3) ^ 2 ≤ κ * ∑ j, g2 (y0, j, x2, x3) ^ 2 := fun y0 =>
    fibre_le (c := c) (μ := 1) (fun i : Fin a => ((y0, i, x2, x3) : BX t a l)) (fun _ => rfl) (key a hla) g2 x1
  have s2 : ∀ y0 y1, g2 (y0, y1, x2, x3) ^ 2 ≤ κ * ∑ j, g3 (y0, y1, j, x3) ^ 2 := fun y0 y1 =>
    fibre_le (c := c) (μ := 2) (fun i : Fin l => ((y0, y1, i, x3) : BX t a l)) (fun _ => rfl) (key l le_rfl) g3 x2
  have s3 : ∀ y0 y1 y2, g3 (y0, y1, y2, x3) ^ 2 ≤ κ * ∑ j, g (y0, y1, y2, j) ^ 2 := fun y0 y1 y2 =>
    fibre_le (c := c) (μ := 3) (fun i : Fin l => ((y0, y1, y2, i) : BX t a l)) (fun _ => rfl) (key l le_rfl) g x3
  have e2 : ∑ y : BX t a l, g y ^ 2 = ∑ y0, ∑ y1, ∑ y2, ∑ y3, g (y0, y1, y2, y3) ^ 2 := by
    rw [Fintype.sum_prod_type]; refine sum_congr rfl fun y0 _ => ?_
    rw [Fintype.sum_prod_type]; refine sum_congr rfl fun y1 _ => ?_
    rw [Fintype.sum_prod_type]
  rw [e2, ← hκ4]
  calc _ ≤ κ * ∑ j, g1 (j, x1, x2, x3) ^ 2 := s0
    _ ≤ κ * ∑ y0, κ * ∑ y1, κ * ∑ y2, κ * ∑ y3, g (y0, y1, y2, y3) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y0 _ => (s1 y0).trans ?_) hκ0
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y1 _ => (s2 y0 y1).trans ?_) hκ0
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun y2 _ => s3 y0 y1 y2) hκ0
    _ = _ := by simp only [← mul_sum]; ring

/-! ## The squares over the whole box -/

/-- The root of the sum of the squares of a function on the box. -/
def l2n (g : BX t a l → ℝ) : ℝ := ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (BX t a l))‖

theorem l2n_sq (g : BX t a l → ℝ) : l2n g ^ 2 = ∑ y, g y ^ 2 := by
  unfold l2n
  rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

theorem l2n_nonneg (g : BX t a l → ℝ) : 0 ≤ l2n g := norm_nonneg _

theorem sup_le_l2 (hlt : l ≤ t) (hla : l ≤ a) (c : Fin 4) {n : ℕ} (hn : n ≤ 4 * l ^ 2) (g : BX t a l → ℝ) : ‖(Pw c ^ n) g‖ ≤ 121 / (n + 1) * l2n g := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (l2n_nonneg g))).2 fun x => ?_
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (l2n_nonneg g))
  rw [mul_pow, l2n_sq]; exact sup_l2 hlt hla c hn g x

/-- The steps on the sums of squares. -/
def Ug (c μ : Fin 4) : EuclideanSpace ℝ (BX t a l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (BX t a l) := iso (shf t a l μ) (eps c μ) (eps_sq c μ)

/-- A function as an element of the space of sums of squares. -/
def toE : (BX t a l → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (BX t a l) where
  toFun g := WithLp.toLp 2 g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Nonempty (BX t a l) := ⟨org⟩

theorem toE_lz (c μ : Fin 4) (n : ℕ) (g : BX t a l → ℝ) : toE ((Lz c μ ^ n) g) = (lz (fw (Ug c μ)) (bw' (Ug c μ)) ^ n) (toE g) :=
  carry_lz toE (fun _ => rfl) (fun _ => rfl) n g

/-- A lazy step does not raise the sum of squares. -/
theorem l2n_lz (c μ : Fin 4) (n : ℕ) (g : BX t a l → ℝ) : l2n ((Lz c μ ^ n) g) ≤ l2n g := by
  show ‖toE ((Lz c μ ^ n) g)‖ ≤ ‖toE g‖
  rw [toE_lz]; exact walk_le _ _ _

theorem l2n_lz1 (c μ : Fin 4) (g : BX t a l → ℝ) : l2n (Lz c μ g) ≤ l2n g := by have := l2n_lz c μ 1 g; rwa [pow_one] at this

/-- **`n` lazy steps smooth a difference.** -/
theorem l2n_dif (c μ : Fin 4) (n : ℕ) (g : BX t a l → ℝ) : l2n ((1 - stp c μ : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) ((Lz c μ ^ n) g)) ≤ 2 / √(n + 1) * l2n g := by
  show ‖toE ((Lz c μ ^ n) g) - Ug c μ (toE ((Lz c μ ^ n) g))‖ ≤ _ * ‖toE g‖
  rw [toE_lz]; exact walk_dif _ _ _

theorem l2n_bck (c μ : Fin 4) (g : BX t a l → ℝ) : l2n (bck c μ g) = l2n g := (Ug c μ).symm.norm_map (toE g)

/-- One difference of a colour. -/
def df (c μ : Fin 4) (g : BX t a l → ℝ) : BX t a l → ℝ := g - stp c μ g

/-- What a lazy step along `μ` takes away. -/
def los (c μ : Fin 4) (g : BX t a l → ℝ) : BX t a l → ℝ := g - Lz c μ g

/-- The loss of one direction, smoothed by its own steps. -/
theorem l2n_loss (c μ : Fin 4) (n : ℕ) (g : BX t a l → ℝ) : l2n ((Lz c μ ^ n) (los c μ g)) ≤ 1 / 2 / √(n + 1) * l2n (df c μ g) := by
  have h := steps (t := t) (a := a) (l := l) c
  have e := congrArg (fun T : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) => T g) (loss_eq (h.vu μ) (h.uv μ) n)
  have e1 : (Lz c μ ^ n) (los c μ g) = -((1 / 4 : ℝ) • bck c μ (df c μ ((Lz c μ ^ n) (df c μ g)))) := e
  have e2 : l2n (-((1 / 4 : ℝ) • bck c μ (df c μ ((Lz c μ ^ n) (df c μ g))))) = 1 / 4 * l2n (df c μ ((Lz c μ ^ n) (df c μ g))) := by
    rw [← l2n_bck c μ (df c μ _)]
    show ‖-((1 / 4 : ℝ) • toE (bck c μ (df c μ ((Lz c μ ^ n) (df c μ g)))))‖ = 1 / 4 * ‖toE (bck c μ (df c μ ((Lz c μ ^ n) (df c μ g))))‖
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  rw [e1, e2]
  calc _ ≤ 1 / 4 * (2 / √(n + 1) * l2n (df c μ g)) := mul_le_mul_of_nonneg_left (l2n_dif c μ n _) (by norm_num)
    _ = _ := by ring

/-! ## Taking the walk apart -/

/-- An operation that does not raise the sum of squares. -/
def Con (X : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) : Prop := ∀ g, l2n (X g) ≤ l2n g

theorem Con.mul {X Y : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)} (hX : Con X) (hY : Con Y) : Con (X * Y) := fun g => (hX (Y g)).trans (hY g)
theorem con_one : Con (1 : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) := fun _ => le_rfl
theorem Con.pow {X : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)} (hX : Con X) (n : ℕ) : Con (X ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact con_one
  | succ n ih => rw [pow_succ]; exact ih.mul hX

theorem con_Lz (c μ : Fin 4) : Con (Lz (t := t) (a := a) (l := l) c μ) := l2n_lz1 c μ

theorem Lz_le (c μ : Fin 4) : ‖Lz (t := t) (a := a) (l := l) c μ‖ ≤ 1 := lz_le ((steps c).nu μ) ((steps c).nv μ)

/-- The walk is one of its directions and the other three. -/
theorem split (c μ : Fin 4) : ∃ K : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ), Pw c = K * Lz c μ ∧ Commute K (Lz c μ) ∧ Con K ∧ ‖K‖ ≤ 1 := by
  have cm := Lz_comm (t := t) (a := a) (l := l) c
  have hn : ∀ i j k : Fin 4, ‖Lz (t := t) (a := a) (l := l) c i * Lz c j * Lz c k‖ ≤ 1 := fun i j k =>
    (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans (mul_le_one₀ (Lz_le c i) (norm_nonneg _) (Lz_le c j))) (norm_nonneg _) (Lz_le c k))
  have hc : ∀ i j k : Fin 4, Con (Lz (t := t) (a := a) (l := l) c i * Lz c j * Lz c k) := fun i j k => ((con_Lz c i).mul (con_Lz c j)).mul (con_Lz c k)
  have hm : ∀ i j k n : Fin 4, Commute (Lz (t := t) (a := a) (l := l) c i * Lz c j * Lz c k) (Lz c n) := fun i j k n => ((cm i n).mul_left (cm j n)).mul_left (cm k n)
  unfold Pw
  fin_cases μ
  · refine ⟨Lz c 1 * Lz c 2 * Lz c 3, ?_, hm _ _ _ _, hc _ _ _, hn _ _ _⟩
    show _ = Lz c 1 * Lz c 2 * Lz c 3 * Lz c 0
    rw [(hm 1 2 3 0).eq]; simp only [mul_assoc]
  · refine ⟨Lz c 0 * Lz c 2 * Lz c 3, ?_, hm _ _ _ _, hc _ _ _, hn _ _ _⟩
    show _ = Lz c 0 * Lz c 2 * Lz c 3 * Lz c 1
    have h := ((cm 1 2).mul_right (cm 1 3)).eq
    calc Lz c 0 * Lz c 1 * Lz c 2 * Lz c 3 = Lz c 0 * (Lz c 1 * (Lz c 2 * Lz c 3)) := by simp only [mul_assoc]
      _ = _ := by rw [h]; simp only [mul_assoc]
  · refine ⟨Lz c 0 * Lz c 1 * Lz c 3, ?_, hm _ _ _ _, hc _ _ _, hn _ _ _⟩
    show _ = Lz c 0 * Lz c 1 * Lz c 3 * Lz c 2
    rw [mul_assoc (Lz c 0 * Lz c 1), (cm 2 3).eq, ← mul_assoc]
  · exact ⟨Lz c 0 * Lz c 1 * Lz c 2, rfl, hm _ _ _ _, hc _ _ _, hn _ _ _⟩

/-- After `4 l²` steps at most half of a colour is left. -/
theorem Pw_half (c : Fin 3) : ‖Pw (t := t) (a := a) (l := l) c.succ ^ (4 * l ^ 2)‖ ≤ 1 / 2 := by
  obtain ⟨ν, hν⟩ := twist (t := t) (a := a) (l := l) c
  obtain ⟨K, h1, h2, -, h4⟩ := split (t := t) (a := a) (l := l) c.succ ν
  have h := steps (t := t) (a := a) (l := l) c.succ
  have h5 : ‖Lz (t := t) (a := a) (l := l) c.succ ν ^ (4 * l ^ 2)‖ ≤ 1 / 2 := by
    refine (lz_small (h.nu ν) (h.nv ν) (h.vu ν) (h.uv ν) hν _).trans ?_
    have h6 : 2 * (l : ℝ) ≤ √(((4 * l ^ 2 : ℕ) : ℝ) + 1) := by refine le_sqrt_of_sq_le ?_; push_cast; nlinarith
    rw [div_le_iff₀ (sqrt_pos.2 (by positivity))]; linarith
  rw [h1, h2.mul_pow]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one' h4 _)).trans h5)

/-- The operations before the direction `μ`. -/
def pre (c : Fin 4) : Fin 4 → ((BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) := ![1, Lz c 0, Lz c 0 * Lz c 1, Lz c 0 * Lz c 1 * Lz c 2]

theorem con_pre (c μ : Fin 4) : Con (pre (t := t) (a := a) (l := l) c μ) := by
  fin_cases μ
  · exact con_one
  · exact con_Lz c 0
  · exact (con_Lz c 0).mul (con_Lz c 1)
  · exact ((con_Lz c 0).mul (con_Lz c 1)).mul (con_Lz c 2)

theorem comm_pre (c μ : Fin 4) : Commute (pre (t := t) (a := a) (l := l) c μ) (Lz c μ) := by
  have cm := Lz_comm (t := t) (a := a) (l := l) c
  fin_cases μ
  · exact Commute.one_left _
  · exact cm 0 1
  · exact (cm 0 2).mul_left (cm 1 2)
  · exact ((cm 0 3).mul_left (cm 1 3)).mul_left (cm 2 3)

/-- What the walk takes away, direction by direction. -/
theorem sub_Pw (c : Fin 4) (g : BX t a l → ℝ) : g - Pw c g = ∑ μ, pre c μ (los c μ g) := by
  have key : ∀ (A B C D : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)), g - A (B (C (D g))) = (g - A g) + A (g - B g) + A (B (g - C g)) + A (B (C (g - D g))) := fun A B C D => by
    simp only [map_sub]; abel
  have ap : ∀ (A B : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) (y : BX t a l → ℝ), (A * B) y = A (B y) := fun _ _ _ => rfl
  have e : Pw c g = Lz c 0 (Lz c 1 (Lz c 2 (Lz c 3 g))) := by unfold Pw; rw [ap, ap, ap]
  have e0 : pre c 0 (los c 0 g) = g - Lz c 0 g := by unfold los; exact rfl
  have e1 : pre c 1 (los c 1 g) = Lz c 0 (g - Lz c 1 g) := by unfold los; exact rfl
  have e2 : pre c 2 (los c 2 g) = Lz c 0 (Lz c 1 (g - Lz c 2 g)) := by
    have p2 : pre (t := t) (a := a) (l := l) c 2 = Lz c 0 * Lz c 1 := rfl
    rw [p2, ap]; unfold los; exact rfl
  have e3 : pre c 3 (los c 3 g) = Lz c 0 (Lz c 1 (Lz c 2 (g - Lz c 3 g))) := by
    have p3 : pre (t := t) (a := a) (l := l) c 3 = Lz c 0 * Lz c 1 * Lz c 2 := rfl
    rw [p3, ap, ap]; unfold los; exact rfl
  rw [Fin.sum_univ_four, e, e0, e1, e2, e3]
  exact key _ _ _ _

/-- A field from what the steps of the walk take away. -/
theorem field_le (c : Fin 3) (g : BX t a l → ℝ) {b : Fin 4 → ℕ → ℝ} (h : ∀ μ, ∀ n < 4 * l ^ 2, ‖(Pw c.succ ^ n) (pre c.succ μ (los c.succ μ g))‖ ≤ b μ n) :
    ‖g‖ ≤ 2 * ∑ μ, ∑ n ∈ range (4 * l ^ 2), b μ n := by
  set N := 4 * l ^ 2
  have h1 := geom_steps (Pw c.succ) N g
  have h2 : ‖(Pw c.succ ^ N) g‖ ≤ 1 / 2 * ‖g‖ := ((Pw c.succ ^ N).le_opNorm g).trans (mul_le_mul_of_nonneg_right (Pw_half c) (norm_nonneg _))
  have h3 : ‖∑ n ∈ range N, (Pw c.succ ^ n) ((1 - Pw c.succ : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) g)‖ ≤ ∑ μ, ∑ n ∈ range N, b μ n := by
    rw [sum_comm]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    have e : (1 - Pw c.succ : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) g = ∑ μ, pre c.succ μ (los c.succ μ g) := sub_Pw _ g
    rw [e, map_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun μ _ => h μ n (mem_range.1 hn))
  have h5 : ‖g‖ ≤ ‖∑ n ∈ range N, (Pw c.succ ^ n) ((1 - Pw c.succ : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) g)‖ + ‖(Pw c.succ ^ N) g‖ := by
    conv_lhs => rw [h1]
    exact norm_add_le _ _
  linarith

/-! ## A value against the squares of the differences -/

theorem sum_cube (N : ℕ) : ∑ n ∈ range N, 1 / √((n : ℝ) + 1) ^ 3 ≤ 3 := by
  have key : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ range N, 1 / √((n : ℝ) + 1) ^ 3 ≤ 3 - 2 / √(N : ℝ) := fun N hN => by
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ N hN ih =>
      rw [sum_range_succ]
      push_cast
      set x := √((N : ℝ) + 1) with hx
      set y := √(N : ℝ) with hy
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hx0 : 0 < x := sqrt_pos.2 (by positivity)
      have hy0 : 0 < y := sqrt_pos.2 hN0
      have hx2 : x ^ 2 = N + 1 := sq_sqrt (by positivity)
      have hy2 : y ^ 2 = N := sq_sqrt hN0.le
      have hyx : y ≤ x := sqrt_le_sqrt (by linarith)
      have h1 : 1 / x ^ 3 ≤ 2 / y - 2 / x := by
        have e : 2 / y - 2 / x = 2 / (x * y * (x + y)) := by
          have : (x - y) * (x + y) = 1 := by nlinarith
          field_simp; linarith
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        have a1 : x * y * (x + y) ≤ x * x * (x + x) := by gcongr
        nlinarith
      linarith
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have := key N h
    have h0 : 0 ≤ 2 / √(N : ℝ) := by positivity
    linarith

/-- One step of the walk on the loss of one direction. -/
theorem term_le (hlt : l ≤ t) (hla : l ≤ a) (c μ : Fin 4) (g : BX t a l → ℝ) {n : ℕ} (hn : n < 4 * l ^ 2) :
    ‖(Pw c ^ n) (pre c μ (los c μ g))‖ ≤ 242 * l2n (df c μ g) * (1 / √((n : ℝ) + 1) ^ 3) := by
  obtain ⟨K, h1, h2, h3, -⟩ := split (t := t) (a := a) (l := l) c μ
  set p := n / 2
  set b := n - n / 2
  have hpb : p + b = n := by omega
  have e0 : Pw c ^ n * pre c μ = Pw c ^ p * (K ^ b * (pre c μ * Lz c μ ^ b)) := by
    rw [← hpb, pow_add, mul_assoc]
    congr 1
    rw [h1, h2.mul_pow, mul_assoc, ((comm_pre c μ).pow_right b).eq]
  have e : (Pw c ^ n) (pre c μ (los c μ g)) = (Pw c ^ p) ((K ^ b) (pre c μ ((Lz c μ ^ b) (los c μ g)))) :=
    congrArg (fun T : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) => T (los c μ g)) e0
  have h4 := sup_le_l2 hlt hla c (show p ≤ 4 * l ^ 2 by omega) ((K ^ b) (pre c μ ((Lz c μ ^ b) (los c μ g))))
  have h5 := ((h3.pow b) _).trans ((con_pre c μ _).trans (l2n_loss c μ b g))
  set x := √((n : ℝ) + 1) with hx
  have hx0 : 0 < x := sqrt_pos.2 (by positivity)
  have hx2 : x ^ 2 = n + 1 := sq_sqrt (by positivity)
  have hp : x ^ 2 / 2 ≤ (p : ℝ) + 1 := by
    have : n ≤ 2 * p + 1 := by omega
    have : (n : ℝ) ≤ 2 * p + 1 := by exact_mod_cast this
    linarith
  have hb : x / 2 ≤ √((b : ℝ) + 1) := by
    refine le_sqrt_of_sq_le ?_
    have : n ≤ 2 * b := by omega
    have : (n : ℝ) ≤ 2 * b := by exact_mod_cast this
    nlinarith
  have hD := l2n_nonneg (df c μ g)
  rw [e]
  calc _ ≤ 121 / ((p : ℝ) + 1) * (1 / 2 / √((b : ℝ) + 1) * l2n (df c μ g)) := h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
    _ ≤ 121 / (x ^ 2 / 2) * (1 / 2 / (x / 2) * l2n (df c μ g)) := by
        refine mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hp) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) hb) hD) (by positivity) (by positivity)
    _ = _ := by field_simp; ring

/-- **A value of a colour against the squares of its differences**, with one number for every box. -/
theorem colour_dif (hlt : l ≤ t) (hla : l ≤ a) (c : Fin 3) (g : BX t a l → ℝ) : ‖g‖ ≤ 1452 * ∑ μ, l2n (df c.succ μ g) := by
  refine (field_le c g fun μ n hn => term_le hlt hla c.succ μ g hn).trans ?_
  have h1 : ∀ μ : Fin 4, ∑ n ∈ range (4 * l ^ 2), 242 * l2n (df c.succ μ g) * (1 / √((n : ℝ) + 1) ^ 3) ≤ 726 * l2n (df c.succ μ g) := fun μ => by
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left (sum_cube (4 * l ^ 2)) (show 0 ≤ 242 * l2n (df c.succ μ g) from mul_nonneg (by norm_num) (l2n_nonneg _))
    linarith
  have h2 := sum_le_sum fun μ (_ : μ ∈ univ) => h1 μ
  rw [← mul_sum] at h2
  linarith

/-! ## A value against the squares of the wave operator -/

theorem term_le2 (hlt : l ≤ t) (hla : l ≤ a) (c μ : Fin 4) (g : BX t a l → ℝ) {n : ℕ} (hn : n < 4 * l ^ 2) :
    ‖(Pw c ^ n) (pre c μ (los c μ g))‖ ≤ 121 * l2n (los c μ g) * (1 / ((n : ℝ) + 1)) :=
  calc _ ≤ 121 / ((n : ℝ) + 1) * l2n (los c μ g) := (sup_le_l2 hlt hla c hn.le _).trans (mul_le_mul_of_nonneg_left (con_pre c μ _) (by positivity))
    _ = _ := by ring

section orth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*} [Fintype ι] (U : ι → H ≃ₗᵢ[ℝ] H)

/-- The second difference along one isometry. -/
def sec (i : ι) (g : H) : H := (g - U i g) - (U i).symm (g - U i g)

theorem inner_sec (i : ι) (g z : H) : inner ℝ (sec U i g) z = inner ℝ (g - U i g) (z - U i z) := by
  have h : inner ℝ ((U i).symm (g - U i g)) z = inner ℝ (g - U i g) (U i z) := by
    rw [← (U i).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  unfold sec
  rw [inner_sub_left, h, ← inner_sub_right]

/-- **Second differences along commuting isometries do not work against each other.** -/
theorem sec_le (hU : ∀ i j g, U i (U j g) = U j (U i g)) (g : H) (k : ι) : ‖sec U k g‖ ≤ ‖∑ i, sec U i g‖ := by
  classical
  have hs : ∀ i j, sec U j g - U i (sec U j g) = sec U j (g - U i g) := fun i j => by
    have h1 : ∀ y, U i ((U j).symm y) = (U j).symm (U i y) := fun y => by
      rw [LinearIsometryEquiv.eq_symm_apply, hU, LinearIsometryEquiv.apply_symm_apply]
    unfold sec
    simp only [map_sub, h1, hU i j]; abel
  have h0 : ∀ i j, 0 ≤ inner ℝ (sec U i g) (sec U j g) := fun i j => by
    rw [inner_sec, hs, real_inner_comm, inner_sec]
    exact real_inner_self_nonneg
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sum_inner]
  refine le_trans ?_ (single_le_sum (f := fun i => inner ℝ (sec U i g) (∑ j, sec U j g)) (fun i _ => by rw [inner_sum]; exact sum_nonneg fun j _ => h0 i j) (mem_univ k))
  simp only [inner_sum]
  exact single_le_sum (f := fun j => inner ℝ (sec U k g) (sec U j g)) (fun j _ => h0 k j) (mem_univ k)

end orth

theorem toE_los (c μ : Fin 4) (g : BX t a l → ℝ) : toE (los c μ g) = (1 / 4 : ℝ) • sec (Ug c) μ (toE g) := by
  have h := congrArg (fun T : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) => T g) (lz_eq ((steps (t := t) (a := a) (l := l) c).vu μ))
  have e : Lz c μ g = (1 / 4 : ℝ) • (g + g + stp c μ g + bck c μ g) := by
    have two : (2 : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) g = g + g := congrArg (fun T : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) => T g) one_add_one_eq_two.symm
    refine Eq.trans h ?_
    show (1 / 4 : ℝ) • ((2 : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) g + stp c μ g + bck c μ g) = _
    rw [two]
  have e2 : los c μ g = (1 / 4 : ℝ) • ((g - stp c μ g) - (bck c μ g - g)) := by unfold los; rw [e]; module
  have e3 : sec (Ug c) μ (toE g) = toE ((g - stp c μ g) - (bck c μ g - g)) := by
    unfold sec
    rw [map_sub, LinearIsometryEquiv.symm_apply_apply]; rfl
  rw [e2, e3, map_smul]

theorem toE_wv (c : Fin 4) (g : BX t a l → ℝ) : toE (wv (stp c) (bck c) g) = ∑ μ, sec (Ug c) μ (toE g) := by
  have h := congrArg (fun T : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) => T g) ((steps (t := t) (a := a) (l := l) c).wv_lz)
  have e : wv (stp c) (bck c) g = ∑ μ, (4 : ℝ) • los c μ g := by
    refine Eq.trans h ?_
    show (∑ μ, (4 : ℝ) • (1 - lz (stp c μ) (bck c μ)) : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ)) g = _
    rw [_root_.sum_apply]; rfl
  rw [e, map_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [map_smul, toE_los, smul_smul]; norm_num

/-- The loss of one direction is at most a quarter of the wave operator. -/
theorem l2n_los (c μ : Fin 4) (g : BX t a l → ℝ) : l2n (los c μ g) ≤ 1 / 4 * l2n (wv (stp c) (bck c) g) := by
  have hU : ∀ i j g, Ug (t := t) (a := a) (l := l) c i (Ug c j g) = Ug c j (Ug c i g) := fun i j g => by
    have h := congrArg (fun T : (BX t a l → ℝ) →L[ℝ] (BX t a l → ℝ) => T (WithLp.ofLp g)) ((steps (t := t) (a := a) (l := l) c).comm i j).eq
    exact congrArg (WithLp.toLp 2) h
  show ‖toE _‖ ≤ 1 / 4 * ‖toE _‖
  rw [toE_los, toE_wv, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  exact mul_le_mul_of_nonneg_left (sec_le (Ug c) hU _ μ) (by norm_num)

/-- **A value of a colour against the squares of the wave operator.** -/
theorem colour_lap (hlt : l ≤ t) (hla : l ≤ a) (c : Fin 3) (g : BX t a l → ℝ) : ‖g‖ ≤ 242 * (1 + log (4 * l ^ 2)) * l2n (wv (stp c.succ) (bck c.succ) g) := by
  have hl : 1 ≤ l := NeZero.pos l
  refine (field_le c g fun μ n hn => term_le2 hlt hla c.succ μ g hn).trans ?_
  have h0 := sum_inv_log (4 * l ^ 2) (by nlinarith)
  push_cast at h0
  have h1 : ∀ μ : Fin 4, ∑ n ∈ range (4 * l ^ 2), 121 * l2n (los c.succ μ g) * (1 / ((n : ℝ) + 1)) ≤ 121 / 4 * (1 + log (4 * l ^ 2)) * l2n (wv (stp c.succ) (bck c.succ) g) := fun μ => by
    rw [← mul_sum]
    have hw := l2n_nonneg (wv (stp c.succ) (bck c.succ) g)
    calc _ ≤ 121 * (1 / 4 * l2n (wv (stp c.succ) (bck c.succ) g)) * (1 + log (4 * l ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (l2n_los c.succ μ g) (by norm_num)) h0 (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  have h2 := sum_le_sum fun μ (_ : μ ∈ univ) => h1 μ
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

/-! ## The quaternions -/

/-- The sum of the squares of a field. -/
def sqs (f : QS (BX t a l)) : ℝ := ∑ x, ‖f x‖ ^ 2

theorem l2n_col (c : Fin 4) (f : QS (BX t a l)) : l2n (col c f) ≤ √(sqs f) := by
  refine le_sqrt_of_sq_le ?_
  rw [l2n_sq]
  exact sum_le_sum fun x _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_comp_le _ _) 2

/-- **A link in the better gauge**: a value of an imaginary field against the squares of its covariant differences, with one number for every box with `l ≤ t, a`. -/
theorem value_dif (hlt : l ≤ t) (hla : l ≤ a) {f : QS (BX t a l)} (hf : ∀ x, (f x).re = 0) : ‖f‖ ≤ 2904 * ∑ μ, √(sqs (f - (bg t a l).TL μ f)) := by
  have h := le_col hf (M := 1452 * ∑ μ, √(sqs (f - (bg t a l).TL μ f))) (by positivity) fun c => by
    refine (colour_dif hlt hla c _).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun μ _ => ?_) (by norm_num))
    have e : df c.succ μ (col c.succ f) = col c.succ (f - (bg t a l).TL μ f) := (col_dif c.succ μ f).symm
    rw [e]; exact l2n_col _ _
  linarith

/-- **The frame in the better gauge**: a value of an imaginary field against the squares of its wave operator. -/
theorem value_lap (hlt : l ≤ t) (hla : l ≤ a) {f : QS (BX t a l)} (hf : ∀ x, (f x).re = 0) : ‖f‖ ≤ 484 * (1 + log (4 * l ^ 2)) * √(sqs ((bg t a l).Lap f)) := by
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.pos l
  have hlog : 0 ≤ log (4 * (l : ℝ) ^ 2) := log_nonneg (by nlinarith)
  have h := le_col hf (M := 242 * (1 + log (4 * l ^ 2)) * √(sqs ((bg t a l).Lap f))) (by positivity) fun c => by
    refine (colour_lap hlt hla c _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← col_Lap]; exact l2n_col _ _
  linarith

end product

end RH.BetterGauge

end

#print axioms RH.BetterGauge.sup_l2
#print axioms RH.BetterGauge.value_dif
#print axioms RH.BetterGauge.value_lap
