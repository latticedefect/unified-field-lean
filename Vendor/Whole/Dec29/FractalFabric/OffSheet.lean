import Vendor.Whole.Dec25.WeakCoupling.LinkTurn

/-!
# Links that point off the sheet never soften it: SU(2), every graph, every coupling

Tom, 2026-12-29: "Count on ℤ⁴ / Count idle walls against turn-carrying surfaces on blocks of the real 4D grid".

At each site of a graph sits a free element `φ` of SU(2), a link that points off the sheet. Along each edge of the graph stands a wall, with the weight of `φ_x A φ_y⁻¹ B⁻¹`, where `A` and `B` are held links of two sheets. SU(2) is the round three-sphere: the half trace of the wall is `φ_x · M φ_y` with `M` a rotation of four-space (`Rot`).

* `Means.recur`: the mean of a product of walls, by turning one site: a wall is taken away and its rotation is passed on to a wall that shares the site. Every coefficient is `≥ 0`.
* **`Means.means_le`**: so the mean of any product of walls is largest in size where no wall is turned.
* **`Means.walls_le`**: hence for any weights that are power series in the half trace with coefficients `≥ 0`, Wilson's among them, the partition function of the free links is largest where nothing is turned: `Z(turned) ≤ Z(not turned)`, on every finite graph, at every coupling, for every turn of the sheets.

`Grid.lean` puts this on the lattice `(ℤ/L)⁴`. It is special to SU(2) as it is proved here: the half trace of a wall is the inner product of the sphere.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.OffSheet

open MeasureTheory StatementsV3 Finset RH.SharedLink
open scoped Matrix

/-! ## Four-vectors -/

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- An element of SU(2) as a point of the three-sphere. -/
def vec (g : SUN 2) : Fin 4 → ℝ := ![c0 g, c1 g, c2 g, c3 g]

lemma vec_sq (g : SUN 2) : ∑ a, vec g a * vec g a = 1 := by
  have := sum_sq g
  simp only [vec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

lemma continuous_vec (a : Fin 4) : Continuous fun g => vec g a := by
  fin_cases a
  · exact continuous_c0
  · exact continuous_c1
  · exact continuous_c2
  · exact continuous_c3

/-- The three directions along the sphere at `v`. -/
def tn (k : Fin 3) (v : Fin 4 → ℝ) : Fin 4 → ℝ := (![![-v 1, v 0, v 3, -v 2], ![-v 2, -v 3, v 0, v 1], ![-v 3, v 2, -v 1, v 0]] : Fin 3 → Fin 4 → ℝ) k

lemma tn_tn (k : Fin 3) (v : Fin 4 → ℝ) (a : Fin 4) : tn k (tn k v) a = -v a := by
  fin_cases k <;> fin_cases a <;> simp [tn]

/-- With `v` they are a frame of four-space. -/
lemma frame {v : Fin 4 → ℝ} (hv : ∑ a, v a * v a = 1) (a b : Fin 4) : ∑ k, tn k v a * tn k v b = (if a = b then 1 else 0) - v a * v b := by
  simp only [Fin.sum_univ_four] at hv
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp [tn] <;> linarith

/-- The three axes. -/
def axis (k : Fin 3) : Axis3 := (![ax1, ax2, ax3] : Fin 3 → Axis3) k

lemma vec_rot (k : Fin 3) (s : ℝ) (g : SUN 2) (a : Fin 4) : vec (rot (axis k) s * g) a = vec g a * Real.cos s + tn k (vec g) a * Real.sin s := by
  fin_cases k <;> fin_cases a <;> simp [vec, tn, axis, c0_mul, c1_mul, c2_mul, c3_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax1, ax2, ax3] <;> ring

/-! ## Rotations -/

/-- A rotation of four-space (or a reflection). -/
def Rot (M : M4) : Prop := Mᵀ * M = 1

lemma Rot.right {M : M4} (h : Rot M) : M * Mᵀ = 1 := mul_eq_one_comm.1 h
lemma Rot.transpose {M : M4} (h : Rot M) : Rot Mᵀ := by unfold Rot; rw [Matrix.transpose_transpose]; exact h.right
lemma Rot.mul {M N : M4} (h : Rot M) (h' : Rot N) : Rot (M * N) := by
  unfold Rot at *
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, h, Matrix.one_mul, h']
lemma rot_one : Rot 1 := by unfold Rot; simp

lemma Rot.trace_le {M : M4} (h : Rot M) : |M.trace| ≤ 4 := by
  have h1 : ∀ a, |M a a| ≤ 1 := fun a => by
    have h2 : ∑ b, M b a * M b a = 1 := by
      have := congrFun (congrFun h a) a
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    have h3 : M a a * M a a ≤ 1 := h2 ▸ single_le_sum (f := fun b => M b a * M b a) (fun b _ => mul_self_nonneg _) (mem_univ a)
    exact abs_le_one_iff_mul_self_le_one.2 h3
  calc |M.trace| ≤ ∑ a, |M a a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 4, (1 : ℝ) := sum_le_sum fun a _ => h1 a
    _ = 4 := by simp

/-! ## Walls -/

/-- A wall between the sites `x` and `y`, with the rotation `M` that the sheets give it. -/
structure Wall (V : Type*) where
  x : V
  y : V
  M : M4

variable {V : Type*}

/-- The bilinear form. -/
def bil (u : Fin 4 → ℝ) (M : M4) (v : Fin 4 → ℝ) : ℝ := ∑ a, ∑ b, u a * M a b * v b

/-- The half trace of a wall. -/
def val (w : Wall V) (φ : V → SUN 2) : ℝ := bil (vec (φ w.x)) w.M (vec (φ w.y))

/-- The same wall with no turn. -/
def flat (w : Wall V) : Wall V := ⟨w.x, w.y, 1⟩

lemma bil_transpose (u v : Fin 4 → ℝ) (M : M4) : bil u Mᵀ v = bil v M u := by
  unfold bil
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [Matrix.transpose_apply]; ring

/-- Two walls at one site, the site summed over the frame: the rotations are composed. -/
lemma glue {u : Fin 4 → ℝ} (hu : ∑ a, u a * u a = 1) (M N : M4) (p q : Fin 4 → ℝ) :
    ∑ k, bil (tn k u) M p * bil (tn k u) N q = bil p (Mᵀ * N) q - bil u M p * bil u N q := by
  have e : ∀ v : Fin 4 → ℝ, bil v M p * bil v N q = ∑ a, ∑ b, (v a * v b) * ((∑ c, M a c * p c) * ∑ d, N b d * q d) := fun v => by
    unfold bil
    have e1 : ∀ (K : M4) (r : Fin 4 → ℝ), ∑ a, ∑ b, v a * K a b * r b = ∑ a, v a * ∑ c, K a c * r c := fun K r =>
      sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    rw [e1, e1, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [e]
  rw [sum_comm]
  have e2 : ∀ a, ∑ k, ∑ b, (tn k u a * tn k u b) * ((∑ c, M a c * p c) * ∑ d, N b d * q d) =
      (∑ c, M a c * p c) * (∑ d, N a d * q d) - ∑ b, (u a * u b) * ((∑ c, M a c * p c) * ∑ d, N b d * q d) := fun a => by
    rw [sum_comm]
    have : ∀ b, ∑ k, (tn k u a * tn k u b) * ((∑ c, M a c * p c) * ∑ d, N b d * q d) =
        (if a = b then (∑ c, M a c * p c) * (∑ d, N b d * q d) else 0) - (u a * u b) * ((∑ c, M a c * p c) * ∑ d, N b d * q d) := fun b => by
      rw [← sum_mul, frame hu]; split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
  simp only [e2, sum_sub_distrib]
  congr 1
  unfold bil
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul_sum, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun a _ => by ring

/-- A wall from a site to itself, summed over the frame: its trace. -/
lemma close {u : Fin 4 → ℝ} (hu : ∑ a, u a * u a = 1) (M : M4) : ∑ k, bil (tn k u) M (tn k u) = M.trace - bil u M u := by
  unfold bil
  rw [sum_comm]
  have : ∀ a, ∑ k, ∑ b, tn k u a * M a b * tn k u b = M a a - ∑ b, u a * M a b * u b := fun a => by
    rw [sum_comm]
    have : ∀ b, ∑ k, tn k u a * M a b * tn k u b = (if a = b then M a b else 0) - u a * M a b * u b := fun b => by
      have h := frame hu a b
      calc _ = M a b * ∑ k, tn k u a * tn k u b := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
        _ = _ := by rw [h]; split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
  simp only [this, sum_sub_distrib, Matrix.trace, Matrix.diag_apply]

lemma bil_le {M : M4} (h : Rot M) {u v : Fin 4 → ℝ} (hu : ∑ a, u a * u a = 1) (hv : ∑ a, v a * v a = 1) : |bil u M v| ≤ 1 := by
  set r : Fin 4 → ℝ := fun a => ∑ b, M a b * v b with hr
  have e : bil u M v = ∑ a, u a * r a := by
    unfold bil
    exact sum_congr rfl fun a _ => by rw [hr, mul_sum]; exact sum_congr rfl fun b _ => by ring
  have hr1 : ∑ a, r a * r a = 1 := by
    have h1 : r = M.mulVec v := rfl
    have h2 : ∑ a, r a * r a = dotProduct (M.mulVec v) (M.mulVec v) := by rw [h1]; rfl
    rw [h2, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]
    exact hv
  have h1 : 0 ≤ ∑ a, (u a - r a) * (u a - r a) := sum_nonneg fun a _ => mul_self_nonneg _
  have h2 : 0 ≤ ∑ a, (u a + r a) * (u a + r a) := sum_nonneg fun a _ => mul_self_nonneg _
  have e1 : ∑ a, (u a - r a) * (u a - r a) = 1 + 1 - 2 * ∑ a, u a * r a := by
    calc _ = ∑ a, u a * u a + ∑ a, r a * r a - 2 * ∑ a, u a * r a := by rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun a _ => by ring
      _ = _ := by rw [hu, hr1]
  have e2 : ∑ a, (u a + r a) * (u a + r a) = 1 + 1 + 2 * ∑ a, u a * r a := by
    calc _ = ∑ a, u a * u a + ∑ a, r a * r a + 2 * ∑ a, u a * r a := by rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
      _ = _ := by rw [hu, hr1]
  rw [e, abs_le]
  constructor <;> linarith

lemma val_le {w : Wall V} (h : Rot w.M) (φ : V → SUN 2) : |val w φ| ≤ 1 := bil_le h (vec_sq _) (vec_sq _)

lemma continuous_bil {Y : Type*} [TopologicalSpace Y] {u v : Y → Fin 4 → ℝ} (M : M4) (hu : ∀ a, Continuous fun y => u y a) (hv : ∀ a, Continuous fun y => v y a) :
    Continuous fun y => bil (u y) M (v y) := by
  unfold bil
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ((hu a).mul continuous_const).mul (hv b)

lemma continuous_val (w : Wall V) : Continuous (val w) :=
  continuous_bil w.M (fun a => (continuous_vec a).comp (continuous_apply _)) fun a => (continuous_vec a).comp (continuous_apply _)

/-! ## Turning one site -/

section turn

variable [DecidableEq V]

/-- The turn of the site `v`. -/
def T (v : V) (k : Fin 3) (s : ℝ) (φ : V → SUN 2) : V → SUN 2 := Function.update φ v (rot (axis k) s * φ v)

lemma T_same (v : V) (k : Fin 3) (s : ℝ) (φ : V → SUN 2) : T v k s φ v = rot (axis k) s * φ v := by unfold T; simp
lemma T_ne {v z : V} (h : z ≠ v) (k : Fin 3) (s : ℝ) (φ : V → SUN 2) : T v k s φ z = φ z := by unfold T; simp [h]
lemma T_zero (v : V) (k : Fin 3) (φ : V → SUN 2) : T v k 0 φ = φ := by unfold T; rw [rot_zero, one_mul, Function.update_eq_self]
lemma T_add (v : V) (k : Fin 3) (s t : ℝ) (φ : V → SUN 2) : T v k (s + t) φ = T v k s (T v k t φ) := by
  unfold T; simp only [Function.update_self, Function.update_idem]; rw [rot_add, mul_assoc]
lemma T_cont (v : V) (k : Fin 3) : Continuous fun p : ℝ × (V → SUN 2) => T v k p.1 p.2 := by
  unfold T
  exact continuous_snd.update v (((continuous_rot _).comp continuous_fst).mul ((continuous_apply v).comp continuous_snd))
lemma T_pres [Fintype V] (v : V) (k : Fin 3) (s : ℝ) : MeasurePreserving (T v k s) (Measure.pi fun _ : V => sunHaar 2) (Measure.pi fun _ : V => sunHaar 2) := by
  have h : ∀ z : V, MeasurePreserving (fun u : SUN 2 => if z = v then rot (axis k) s * u else u) (sunHaar 2) (sunHaar 2) := fun z => by
    by_cases hz : z = v
    · simp only [hz, if_true]; exact measurePreserving_mul_left (sunHaar 2) _
    · simp only [hz, if_false]; exact MeasurePreserving.id _
  have e : T v k s = fun (φ : V → SUN 2) z => if z = v then rot (axis k) s * φ z else φ z := by
    funext φ z
    by_cases hz : z = v
    · subst hz; rw [T_same, if_pos rfl]
    · rw [T_ne hz, if_neg hz]
  rw [e]; exact measurePreserving_pi (fun _ : V => sunHaar 2) (fun _ : V => sunHaar 2) h

/-- How the vector at the site `z` moves. -/
def dv (v : V) (k : Fin 3) (φ : V → SUN 2) (z : V) : Fin 4 → ℝ := if z = v then tn k (vec (φ v)) else 0

lemma vec_move (v : V) (k : Fin 3) (φ : V → SUN 2) (z : V) (a : Fin 4) : HasDerivAt (fun s => vec (T v k s φ z) a) (dv v k φ z a) 0 := by
  unfold dv
  by_cases hz : z = v
  · subst hz
    simp only [T_same, vec_rot, if_true]
    exact hasDerivAt_cs _ _
  · simp only [T_ne hz, if_neg hz]
    exact hasDerivAt_const _ _

lemma tn_move (v : V) (k : Fin 3) (φ : V → SUN 2) (a : Fin 4) : HasDerivAt (fun s => tn k (vec (T v k s φ v)) a) (-vec (φ v) a) 0 := by
  have e : ∀ s, tn k (vec (T v k s φ v)) a = tn k (vec (φ v)) a * Real.cos s + (-vec (φ v) a) * Real.sin s := fun s => by
    have h : ∀ b, vec (T v k s φ v) b = vec (φ v) b * Real.cos s + tn k (vec (φ v)) b * Real.sin s := fun b => by rw [T_same, vec_rot]
    rw [← tn_tn k (vec (φ v)) a]
    fin_cases k <;> fin_cases a <;> simp only [tn, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢ <;> rw [h] <;> simp <;> ring
  simp only [e]
  exact hasDerivAt_cs _ _

lemma bil_move {u v : ℝ → Fin 4 → ℝ} {u' v' : Fin 4 → ℝ} (M : M4) (hu : ∀ a, HasDerivAt (fun s => u s a) (u' a) 0) (hv : ∀ a, HasDerivAt (fun s => v s a) (v' a) 0) :
    HasDerivAt (fun s => bil (u s) M (v s)) (bil u' M (v 0) + bil (u 0) M v') 0 := by
  unfold bil
  have h : ∀ a b, HasDerivAt (fun s => u s a * M a b * v s b) (u' a * M a b * v 0 b + u 0 a * M a b * v' b) 0 := fun a b => ((hu a).mul_const _).mul (hv b)
  refine (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => h a b).congr_deriv ?_
  simp only [sum_add_distrib]

/-- How a wall moves. -/
def dval (v : V) (k : Fin 3) (w : Wall V) (φ : V → SUN 2) : ℝ := bil (dv v k φ w.x) w.M (vec (φ w.y)) + bil (vec (φ w.x)) w.M (dv v k φ w.y)

lemma val_move (v : V) (k : Fin 3) (w : Wall V) (φ : V → SUN 2) : HasDerivAt (fun s => val w (T v k s φ)) (dval v k w φ) 0 := by
  have h := bil_move w.M (vec_move v k φ w.x) (vec_move v k φ w.y)
  simp only [T_zero] at h
  exact h

lemma bil_zero_left (M : M4) (v : Fin 4 → ℝ) : bil 0 M v = 0 := by simp [bil]
lemma bil_zero_right (M : M4) (v : Fin 4 → ℝ) : bil v M 0 = 0 := by simp [bil]

end turn

end RH.OffSheet

end
