import Mathlib

/-!
# Springs as quantum particles: Planck's rule and the lowest state, from the commutator alone

Tom, 2026-12-31: "Yes, quantum"; "everything is really small here and quantized but that it".

Any number of cells, `ι`, each with one coordinate, joined by springs `½ c² x·Mx`, `M` a symmetric matrix. The states are the smooth complex functions of the coordinates (`Sm`), the momentum is `−iħ ∂`, and the Hamiltonian is `H = −(ħ²/2) ∑ ∂² + ½ c² x·Mx`.

* **`planck`**: if `M u = ν² u` then `H R = R H + ħ(cν) R` for `R = cν (u·x) − ħ (u·∂)`. So `R` takes a state of energy `E` to one of energy `E + ħω`, `ω = cν` (**`climb`**): a wave of the frequency `ω` takes energy in portions of `ħω`. It follows from `[∂, x] = 1` and is not put in.
* **`flip_counts`**: turning every cell to its flip, `x ↦ −x`, commutes with `H` and anticommutes with every `R`: each quantum changes the sign, and `n` of them give `(−1)ⁿ`.
* **`floor_eq`**: for `K` symmetric with `K² = M`: `2H = ∑ B A + ħc tr K`, `A = ħ∂ + cKx`, `B = −ħ∂ + cKx`. **`ground_state`**: the bell `exp(−(c/2ħ) x·Kx)` has the energy `½ħc tr K`, half a quantum for every frequency.
* **`all_levels`**: put any list of quanta on the bell, of any waves of the springs. The state is not zero (`up_ne`: a step up kills nothing that some steps down kill), its energy is `½ħc tr K` and `ħω` for each of them, and its sign under the flip is `−1` to their number.

**Triviality check.** This is the textbook oscillator. It is here because the tree did not have it as operators on functions, and because Planck's rule was used as a reading in `Travel.lean`. Not here: that the bell is the least energy of all, and that there are no other levels (both textbook).
-/

set_option autoImplicit false

noncomputable section

namespace RH.Oscillators

open Finset MeasureTheory
open scoped ContDiff ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-! ## 1. The states and the two operators -/

/-- The smooth complex functions of the coordinates. -/
def Sm (ι : Type*) [Fintype ι] : Submodule ℂ ((ι → ℝ) → ℂ) where
  carrier := {F | ContDiff ℝ ∞ F}
  zero_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : ι → ℝ => (0 : ℂ))
  add_mem' {F G} (h : ContDiff ℝ ∞ F) (h' : ContDiff ℝ ∞ G) := (h.add h' : ContDiff ℝ ∞ (F + G))
  smul_mem' a F (h : ContDiff ℝ ∞ F) := (contDiff_const.smul h : ContDiff ℝ ∞ (a • F))

theorem sm_smooth (F : Sm ι) : ContDiff ℝ ∞ F.1 := F.2

theorem sm_diff (F : Sm ι) : Differentiable ℝ F.1 := (sm_smooth F).differentiable (by simp)

/-- The coordinate of the cell `i`. -/
def X (i : ι) : Module.End ℂ (Sm ι) where
  toFun F := ⟨fun x => (x i : ℂ) * F.1 x, ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)).mul (sm_smooth F) : ContDiff ℝ ∞ fun x : ι → ℝ => (x i : ℂ) * F.1 x)⟩
  map_add' F G := by ext x; exact mul_add _ _ _
  map_smul' a F := by ext x; exact mul_left_comm _ _ _

/-- The flip of every cell, `x ↦ −x`. -/
def Flip : Module.End ℂ (Sm ι) where
  toFun F := ⟨fun x => F.1 (-x), ((sm_smooth F).comp contDiff_neg : ContDiff ℝ ∞ fun x : ι → ℝ => F.1 (-x))⟩
  map_add' F G := by ext x; rfl
  map_smul' a F := by ext x; rfl

variable [DecidableEq ι]

/-- Its derivative. -/
def D (i : ι) : Module.End ℂ (Sm ι) where
  toFun F := ⟨fun x => fderiv ℝ F.1 x (Pi.single i 1), (((sm_smooth F).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const : ContDiff ℝ ∞ fun x => fderiv ℝ F.1 x (Pi.single i 1))⟩
  map_add' F G := by
    ext x
    show fderiv ℝ (F.1 + G.1) x _ = fderiv ℝ F.1 x _ + fderiv ℝ G.1 x _
    rw [fderiv_add (sm_diff F x) (sm_diff G x)]; rfl
  map_smul' a F := by
    ext x
    show fderiv ℝ (a • F.1) x _ = a * fderiv ℝ F.1 x _
    rw [fderiv_const_smul (sm_diff F x)]; rfl

omit [DecidableEq ι] in
theorem X_apply (i : ι) (F : Sm ι) (x : ι → ℝ) : (X i F).1 x = (x i : ℂ) * F.1 x := rfl

theorem D_apply (i : ι) (F : Sm ι) (x : ι → ℝ) : (D i F).1 x = fderiv ℝ F.1 x (Pi.single i 1) := rfl

omit [DecidableEq ι] in
theorem X_comm (i j : ι) : X i * X j = X j * X i := by
  ext F x; exact mul_left_comm _ _ _

theorem D_comm (i j : ι) : D i * D j = D j * D i := by
  ext F x
  have hF := (sm_smooth F)
  have hd : Differentiable ℝ (fderiv ℝ F.1) := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e : ∀ i j : ι, (D i (D j F)).1 x = fderiv ℝ (fderiv ℝ F.1) x (Pi.single i 1) (Pi.single j 1) := fun i j => by
    show fderiv ℝ (fun x => fderiv ℝ F.1 x (Pi.single j 1)) x (Pi.single i 1) = _
    rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
    simp
  have hs : IsSymmSndFDerivAt ℝ F.1 x := hF.contDiffAt.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  show (D i (D j F)).1 x = (D j (D i F)).1 x
  rw [e, e]; exact hs _ _

/-- **The commutator**, `[∂_i, x_j] = δ_ij`. -/
theorem D_X (i j : ι) : D i * X j = X j * D i + if i = j then 1 else 0 := by
  ext F x
  have h1 : HasFDerivAt (fun x : ι → ℝ => ((x j : ℝ) : ℂ)) (Complex.ofRealCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j) x :=
    (Complex.ofRealCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasFDerivAt
  have h2 := h1.mul (sm_diff F x).hasFDerivAt
  have e : (D i (X j F)).1 x = (x j : ℂ) * fderiv ℝ F.1 x (Pi.single i 1) + F.1 x * (((Pi.single i 1 : ι → ℝ) j : ℝ) : ℂ) := by
    show fderiv ℝ ((fun x : ι → ℝ => ((x j : ℝ) : ℂ)) * F.1) x (Pi.single i 1) = _
    rw [h2.fderiv]; simp
  show (D i (X j F)).1 x = (x j : ℂ) * fderiv ℝ F.1 x (Pi.single i 1) + ((if i = j then (1 : Module.End ℂ (Sm ι)) else 0) F).1 x
  rw [e]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Pi.single_apply, Ne.symm h]

omit [DecidableEq ι] in
theorem Flip_X (i : ι) : Flip * X i = (-1 : ℂ) • (X i * Flip) := by
  ext F x
  show (((-x) i : ℝ) : ℂ) * F.1 (-x) = (-1 : ℂ) * ((x i : ℂ) * F.1 (-x))
  simp

theorem Flip_D (i : ι) : Flip * D i = (-1 : ℂ) • (D i * Flip) := by
  ext F x
  have h : HasFDerivAt (fun x : ι → ℝ => F.1 (-x)) ((fderiv ℝ F.1 (-x)).comp (-(ContinuousLinearMap.id ℝ (ι → ℝ)))) x := (sm_diff F (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  show fderiv ℝ F.1 (-x) (Pi.single i 1) = (-1 : ℂ) * fderiv ℝ (fun x => F.1 (-x)) x (Pi.single i 1)
  rw [h.fderiv]; simp

/-! ## 2. Springs -/

/-- `∑ u_i x_i`. -/
def Xv (u : ι → ℂ) : Module.End ℂ (Sm ι) := ∑ i, u i • X i

/-- `∑ u_i ∂_i`. -/
def Dv (u : ι → ℂ) : Module.End ℂ (Sm ι) := ∑ i, u i • D i

/-- The Laplacian. -/
def Lap : Module.End ℂ (Sm ι) := ∑ i, D i * D i

/-- `x·Mx`. -/
def Spr (M : Matrix ι ι ℝ) : Module.End ℂ (Sm ι) := ∑ i, ∑ j, (M i j : ℂ) • (X i * X j)

/-- **The Hamiltonian** `−(ħ²/2) ∑ ∂² + ½ c² x·Mx`. -/
def Ham (ħ c : ℝ) (M : Matrix ι ι ℝ) : Module.End ℂ (Sm ι) := (-(ħ : ℂ) ^ 2 / 2) • Lap + ((c : ℂ) ^ 2 / 2) • Spr M

/-- **The step up**: it adds one quantum of the wave `u`. -/
def Up (ħ c ν : ℝ) (u : ι → ℂ) : Module.End ℂ (Sm ι) := ((c : ℂ) * ν) • Xv u + (-(ħ : ℂ)) • Dv u

/-- **The step down.** -/
def Down (ħ c ν : ℝ) (u : ι → ℂ) : Module.End ℂ (Sm ι) := ((c : ℂ) * ν) • Xv u + (ħ : ℂ) • Dv u

theorem lap_x (j : ι) : Lap * X j = X j * Lap + (2 : ℂ) • D j := by
  have h : ∀ i : ι, D i * D i * X j = X j * (D i * D i) + if i = j then (2 : ℂ) • D i else 0 := fun i => by
    rw [mul_assoc, D_X, mul_add, ← mul_assoc, D_X]
    by_cases h : i = j
    · subst h; simp only [if_true, add_mul, one_mul, mul_one, mul_assoc]; rw [two_smul]; abel
    · simp [h, mul_assoc]
  simp only [Lap, Finset.sum_mul, Finset.mul_sum, h, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq' univ j fun i => (2 : ℂ) • D i, if_pos (Finset.mem_univ j)]

theorem lap_d (j : ι) : Lap * D j = D j * Lap := by
  simp only [Lap, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, D_comm i j, ← mul_assoc, D_comm i j, mul_assoc]

omit [DecidableEq ι] in
theorem spr_x (M : Matrix ι ι ℝ) (k : ι) : Spr M * X k = X k * Spr M := by
  simp only [Spr, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_assoc, X_comm j k, ← mul_assoc, X_comm i k, mul_assoc]

theorem d_spr (M : Matrix ι ι ℝ) (k : ι) : D k * Spr M = Spr M * D k + ∑ i, ((M k i : ℂ) + (M i k : ℂ)) • X i := by
  have h : ∀ i j : ι, D k * (X i * X j) = X i * X j * D k + ((if k = i then X j else 0) + if k = j then X i else 0) := fun i j => by
    rw [← mul_assoc, D_X, add_mul, mul_assoc, D_X, mul_add, ← mul_assoc]
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2] <;> abel
  simp only [Spr, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, h, smul_add, Finset.sum_add_distrib, add_smul]
  congr 1
  congr 1
  · rw [Finset.sum_eq_single k (fun i _ hi => by simp [Ne.symm hi]) (fun h => absurd (Finset.mem_univ k) h)]
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ k) h)]
    simp

theorem lap_X (u : ι → ℂ) : Lap * Xv u = Xv u * Lap + (2 : ℂ) • Dv u := by
  simp only [Xv, Dv, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, lap_x, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem lap_D (u : ι → ℂ) : Lap * Dv u = Dv u * Lap := by
  simp only [Dv, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, lap_d]

omit [DecidableEq ι] in
theorem spr_X (M : Matrix ι ι ℝ) (u : ι → ℂ) : Spr M * Xv u = Xv u * Spr M := by
  simp only [Xv, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, spr_x]

/-- **A wave of the springs**: `M u = ν² u`. -/
def IsMode (M : Matrix ι ι ℝ) (ν : ℝ) (u : ι → ℂ) : Prop := ∀ i, ∑ j, (M i j : ℂ) * u j = (ν : ℂ) ^ 2 * u i

theorem spr_D {M : Matrix ι ι ℝ} (hM : ∀ i j, M i j = M j i) {ν : ℝ} {u : ι → ℂ} (hu : IsMode M ν u) : Spr M * Dv u = Dv u * Spr M + (-(2 * (ν : ℂ) ^ 2)) • Xv u := by
  have key : Dv u * Spr M = Spr M * Dv u + (2 * (ν : ℂ) ^ 2) • Xv u := by
    simp only [Dv, Xv, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, d_spr, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    have h := hu i
    rw [mul_assoc, ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hM k i]; ring
  rw [key]; module

/-- **Planck's rule**: a step up adds `ħ(cν)` to the energy, whatever the state. -/
theorem planck (ħ c : ℝ) {M : Matrix ι ι ℝ} (hM : ∀ i j, M i j = M j i) {ν : ℝ} {u : ι → ℂ} (hu : IsMode M ν u) :
    Ham ħ c M * Up ħ c ν u = Up ħ c ν u * Ham ħ c M + ((ħ * (c * ν) : ℝ) : ℂ) • Up ħ c ν u := by
  simp only [Ham, Up, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, lap_X, lap_D, spr_X, spr_D hM hu]
  push_cast
  module

theorem planck_down (ħ c : ℝ) {M : Matrix ι ι ℝ} (hM : ∀ i j, M i j = M j i) {ν : ℝ} {u : ι → ℂ} (hu : IsMode M ν u) :
    Ham ħ c M * Down ħ c ν u = Down ħ c ν u * Ham ħ c M + (-((ħ * (c * ν) : ℝ) : ℂ)) • Down ħ c ν u := by
  simp only [Ham, Down, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, lap_X, lap_D, spr_X, spr_D hM hu]
  push_cast
  module

/-- **The energy climbs in whole steps**: `n` steps up take the energy `E` to `E + n ħω`, `ω = cν`. -/
theorem climb (ħ c : ℝ) {M : Matrix ι ι ℝ} (hM : ∀ i j, M i j = M j i) {ν : ℝ} {u : ι → ℂ} (hu : IsMode M ν u) {F : Sm ι} {E : ℝ} (hF : Ham ħ c M F = (E : ℂ) • F) (n : ℕ) :
    Ham ħ c M ((Up ħ c ν u ^ n) F) = ((E + n * (ħ * (c * ν)) : ℝ) : ℂ) • (Up ħ c ν u ^ n) F := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have h := congrArg (fun T : Module.End ℂ (Sm ι) => T ((Up ħ c ν u ^ n) F)) (planck ħ c hM hu)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at h
    rw [pow_succ', Module.End.mul_apply, h, ih, map_smul, ← add_smul]
    congr 1; push_cast; ring

/-! ## 3. The flip counts the quanta -/

theorem Flip_Up (ħ c ν : ℝ) (u : ι → ℂ) : Flip * Up ħ c ν u = (-1 : ℂ) • (Up ħ c ν u * Flip) := by
  have h1 : Flip * Xv u = (-1 : ℂ) • (Xv u * Flip) := by
    simp only [Xv, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Flip_X, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have h2 : Flip * Dv u = (-1 : ℂ) • (Dv u * Flip) := by
    simp only [Dv, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Flip_D, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  simp only [Up, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
  module

/-- The flip is a symmetry. -/
theorem Flip_Ham (ħ c : ℝ) (M : Matrix ι ι ℝ) : Flip * Ham ħ c M = Ham ħ c M * Flip := by
  have h1 : ∀ i : ι, Flip * (D i * D i) = D i * D i * Flip := fun i => by rw [← mul_assoc, Flip_D, smul_mul_assoc, mul_assoc, Flip_D, mul_smul_comm, smul_smul, mul_assoc]; norm_num
  have h2 : ∀ i j : ι, Flip * (X i * X j) = X i * X j * Flip := fun i j => by rw [← mul_assoc, Flip_X, smul_mul_assoc, mul_assoc, Flip_X, mul_smul_comm, smul_smul, mul_assoc]; norm_num
  simp only [Ham, Lap, Spr, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, h1, h2]

/-- **The flip counts the quanta**: on a state it keeps, `n` steps up give the sign `(−1)ⁿ`. -/
theorem flip_counts (ħ c ν : ℝ) (u : ι → ℂ) {F : Sm ι} (hF : Flip F = F) (n : ℕ) : Flip ((Up ħ c ν u ^ n) F) = (-1 : ℂ) ^ n • (Up ħ c ν u ^ n) F := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have h := congrArg (fun T : Module.End ℂ (Sm ι) => T ((Up ħ c ν u ^ n) F)) (Flip_Up ħ c ν u)
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
    rw [pow_succ', Module.End.mul_apply, h, ih, map_smul, smul_smul, pow_succ']

/-! ## 4. The lowest state -/

/-- `(Kx)_k` as an operator. -/
def Kx (K : Matrix ι ι ℝ) (k : ι) : Module.End ℂ (Sm ι) := ∑ j, (K k j : ℂ) • X j

/-- `A_k = ħ∂_k + c(Kx)_k`. -/
def Ann (ħ c : ℝ) (K : Matrix ι ι ℝ) (k : ι) : Module.End ℂ (Sm ι) := (ħ : ℂ) • D k + (c : ℂ) • Kx K k

/-- `B_k = −ħ∂_k + c(Kx)_k`. -/
def Cre (ħ c : ℝ) (K : Matrix ι ι ℝ) (k : ι) : Module.End ℂ (Sm ι) := -(ħ : ℂ) • D k + (c : ℂ) • Kx K k

theorem d_Kx (K : Matrix ι ι ℝ) (k : ι) : D k * Kx K k = Kx K k * D k + (K k k : ℂ) • 1 := by
  simp only [Kx, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, D_X, smul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]

theorem sum_Kx {K M : Matrix ι ι ℝ} (hK : ∀ i j, K i j = K j i) (hKM : K * K = M) : ∑ k, Kx K k * Kx K k = Spr M := by
  subst hKM
  have h : ∀ k, Kx K k * Kx K k = ∑ i, ∑ j, ((K k i * K k j : ℝ) : ℂ) • (X i * X j) := fun k => by
    simp only [Kx, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [X_comm j i]; congr 1; push_cast; ring
  simp only [h, Spr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, Matrix.mul_apply]
  congr 1
  push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [hK k i]

/-- **Twice the energy is a sum of squares and half quanta**: `2H = ∑ B A + ħc tr K`. -/
theorem floor_eq (ħ c : ℝ) {K M : Matrix ι ι ℝ} (hK : ∀ i j, K i j = K j i) (hKM : K * K = M) :
    (2 : ℂ) • Ham ħ c M = ∑ k, Cre ħ c K k * Ann ħ c K k + ((ħ * c * K.trace : ℝ) : ℂ) • 1 := by
  have h : ∀ k, Cre ħ c K k * Ann ħ c K k = (-(ħ : ℂ) ^ 2) • (D k * D k) + ((c : ℂ) ^ 2) • (Kx K k * Kx K k) + (-((ħ : ℂ) * c * K k k)) • 1 := fun k => by
    simp only [Cre, Ann, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, d_Kx]
    module
  simp only [h, Finset.sum_add_distrib, ← Finset.smul_sum, sum_Kx hK hKM]
  rw [← Finset.sum_smul, Finset.sum_neg_distrib, ← Finset.mul_sum, Ham, Lap, Matrix.trace]
  simp only [Matrix.diag_apply]
  push_cast
  module

/-- The exponent of the bell. -/
def bellE (ħ c : ℝ) (K : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := -(c / (2 * ħ)) * ∑ i, ∑ j, K i j * (x i * x j)

omit [DecidableEq ι] in
theorem bellE_smooth (ħ c : ℝ) (K : Matrix ι ι ℝ) : ContDiff ℝ ∞ (bellE ħ c K) :=
  contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul ((contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ j)))

/-- **The bell** `exp(−(c/2ħ) x·Kx)`. -/
def bell (ħ c : ℝ) (K : Matrix ι ι ℝ) : Sm ι := ⟨fun x => ((Real.exp (bellE ħ c K x) : ℝ) : ℂ), (Complex.ofRealCLM.contDiff.comp (bellE_smooth ħ c K).exp : ContDiff ℝ ∞ fun x => ((Real.exp (bellE ħ c K x) : ℝ) : ℂ))⟩

theorem ann_bell {ħ : ℝ} (hħ : ħ ≠ 0) (c : ℝ) {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = K j i) (k : ι) : Ann ħ c K k (bell ħ c K) = 0 := by
  ext x
  have hp : ∀ i : ι, HasFDerivAt (fun x : ι → ℝ => x i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) x := fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt
  have h1 : HasFDerivAt (bellE ħ c K) (-(c / (2 * ħ)) • ∑ i, ∑ j, K i j • (x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j + x j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)) x := by
    unfold bellE
    exact (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ((hp i).mul (hp j)).const_mul (K i j)).const_mul _
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp x h1.exp
  have h3 : fderiv ℝ (bell ħ c K).1 x (Pi.single k 1) = ((Real.exp (bellE ħ c K x) * (-(c / ħ) * ∑ j, K k j * x j) : ℝ) : ℂ) := by
    show fderiv ℝ (⇑Complex.ofRealCLM ∘ fun x => Real.exp (bellE ħ c K x)) x _ = _
    rw [h2.fderiv]
    have e : ∑ i, ∑ j, K i j * (x i * (Pi.single k 1 : ι → ℝ) j + x j * (Pi.single k 1 : ι → ℝ) i) = 2 * ∑ j, K k j * x j := by
      simp only [mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Finset.sum_comm (f := fun i j => if i = k then K i j * x j else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [two_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [hK j k]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, _root_.sum_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.ofRealCLM_apply, e]
    congr 1; field_simp
  show (ħ : ℂ) * fderiv ℝ (bell ħ c K).1 x (Pi.single k 1) + (c : ℂ) * ((Kx K k) (bell ħ c K)).1 x = 0
  have h4 : ((Kx K k) (bell ħ c K)).1 x = ((∑ j, K k j * x j : ℝ) : ℂ) * ((Real.exp (bellE ħ c K x) : ℝ) : ℂ) := by
    have h5 : (Kx K k) (bell ħ c K) = ∑ j, (K k j : ℂ) • X j (bell ħ c K) := by simp only [Kx, LinearMap.sum_apply, LinearMap.smul_apply]
    have h6 : ((∑ j, (K k j : ℂ) • X j (bell ħ c K) : Sm ι) : (ι → ℝ) → ℂ) x = ∑ j, (K k j : ℂ) * ((x j : ℂ) * ((Real.exp (bellE ħ c K x) : ℝ) : ℂ)) := by
      rw [Submodule.coe_sum, Finset.sum_apply]; rfl
    rw [h5, h6, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.ofReal_mul]; ring
  rw [h3, h4]
  push_cast
  have : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  field_simp; ring

/-- **The bell has half a quantum for every frequency**: its energy is `½ ħc tr K`. -/
theorem ground_state {ħ : ℝ} (hħ : ħ ≠ 0) (c : ℝ) {K M : Matrix ι ι ℝ} (hK : ∀ i j, K i j = K j i) (hKM : K * K = M) :
    Ham ħ c M (bell ħ c K) = ((ħ * c * K.trace / 2 : ℝ) : ℂ) • bell ħ c K := by
  have h := congrArg (fun T : Module.End ℂ (Sm ι) => T (bell ħ c K)) (floor_eq ħ c hK hKM)
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, ann_bell hħ c hK, map_zero, Finset.sum_const_zero, zero_add, Module.End.one_apply] at h
  have h2 := congrArg (fun F : Sm ι => (1 / 2 : ℂ) • F) h
  simp only [smul_smul] at h2
  rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h2
  rw [h2]; congr 1; push_cast; ring

omit [DecidableEq ι] in
/-- The flip keeps the bell. -/
theorem flip_bell (ħ c : ℝ) (K : Matrix ι ι ℝ) : Flip (bell ħ c K) = bell ħ c K := by
  ext x
  show ((Real.exp (bellE ħ c K (-x)) : ℝ) : ℂ) = ((Real.exp (bellE ħ c K x) : ℝ) : ℂ)
  congr 2
  simp [bellE]

/-- **Every number of quanta**: from the bell, `n` steps up have the energy `½ ħc tr K + n ħω` and the sign `(−1)ⁿ`. -/
theorem levels {ħ : ℝ} (hħ : ħ ≠ 0) (c : ℝ) {K M : Matrix ι ι ℝ} (hK : ∀ i j, K i j = K j i) (hKM : K * K = M) {ν : ℝ} {u : ι → ℂ} (hu : IsMode M ν u) (n : ℕ) :
    Ham ħ c M ((Up ħ c ν u ^ n) (bell ħ c K)) = ((ħ * c * K.trace / 2 + n * (ħ * (c * ν)) : ℝ) : ℂ) • (Up ħ c ν u ^ n) (bell ħ c K) ∧
      Flip ((Up ħ c ν u ^ n) (bell ħ c K)) = (-1 : ℂ) ^ n • (Up ħ c ν u ^ n) (bell ħ c K) := by
  have hM : ∀ i j, M i j = M j i := fun i j => by
    rw [← hKM, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hK i k, hK k j, mul_comm]
  exact ⟨climb ħ c hM hu (ground_state hħ c hK hKM) n, flip_counts ħ c ν u (flip_bell ħ c K) n⟩

/-! ## 5. The states are there -/

theorem Dv_Xv (v u : ι → ℂ) : Dv v * Xv u = Xv u * Dv v + (∑ i, v i * u i) • 1 := by
  have h : ∀ i j : ι, (v i • D i) * (u j • X j) = (u j • X j) * (v i • D i) + (if i = j then v i * u j else 0) • (1 : Module.End ℂ (Sm ι)) := fun i j => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, D_X, smul_add, mul_comm (u j)]
    congr 1
    split_ifs <;> simp
  rw [Dv, Xv, Finset.sum_mul_sum]
  simp only [h, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul_sum, Finset.sum_comm]
  · simp only [← Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp

omit [DecidableEq ι] in
theorem Xv_comm (v u : ι → ℂ) : Xv v * Xv u = Xv u * Xv v := by
  rw [Xv, Xv, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [smul_mul_smul_comm, smul_mul_smul_comm, X_comm, mul_comm]

theorem Dv_comm (v u : ι → ℂ) : Dv v * Dv u = Dv u * Dv v := by
  rw [Dv, Dv, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [smul_mul_smul_comm, smul_mul_smul_comm, D_comm, mul_comm]

/-- A step down past a step up leaves a number. -/
theorem Down_Up (ħ c μ ν : ℝ) (v u : ι → ℂ) : Down ħ c μ v * Up ħ c ν u = Up ħ c ν u * Down ħ c μ v + ((ħ : ℂ) * (c * (μ + ν)) * ∑ i, v i * u i) • 1 := by
  have h1 := Xv_comm v u
  have h2 := Dv_comm v u
  have h3 : ∑ i, u i * v i = ∑ i, v i * u i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [Down, Up, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Dv_Xv, h1, h2, h3]
  module

/-- `[T, U] = s` gives `[T^{m+1}, U] = (m+1) s T^m`. -/
theorem pow_comm {V : Type*} [AddCommGroup V] [Module ℂ V] {T U : Module.End ℂ V} {s : ℂ} (h : T * U = U * T + s • 1) (m : ℕ) : T ^ (m + 1) * U = U * T ^ (m + 1) + (((m : ℂ) + 1) * s) • T ^ m := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have e : T ^ (m + 1 + 1) * U = T * (T ^ (m + 1) * U) := by rw [pow_succ' T (m + 1), mul_assoc]
    rw [e, ih, mul_add, ← mul_assoc, h, add_mul, mul_assoc, ← pow_succ' T (m + 1), smul_mul_assoc, one_mul, mul_smul_comm, ← pow_succ' T m, add_assoc, ← add_smul]
    congr 2; push_cast; ring

/-- What some steps down bring to nothing, a step up does not. -/
theorem up_ne {V : Type*} [AddCommGroup V] [Module ℂ V] {T U : Module.End ℂ V} {s : ℂ} (h : T * U = U * T + s • 1) (hs : s ≠ 0) {F : V} (hF : F ≠ 0) {m : ℕ} (hm : (T ^ m) F = 0) : U F ≠ 0 := by
  classical
  intro h0
  have hex : ∃ m, (T ^ m) F = 0 := ⟨m, hm⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hF (by have := Nat.find_spec hex; rw [h] at this; simpa using this)
  have h1 : (T ^ (j + 1)) F = 0 := hj ▸ Nat.find_spec hex
  have h2 : (T ^ j) F ≠ 0 := Nat.find_min hex (by omega)
  have h3 := congrArg (fun S : Module.End ℂ V => S F) (pow_comm h j)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, h0, h1, map_zero, zero_add] at h3
  rcases smul_eq_zero.1 h3.symm with h4 | h4
  · exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero j) hs h4
  · exact h2 h4

/-- The root of the springs has the wave with the frequency itself: `K u = ν u`. -/
theorem mode_root {K M : Matrix ι ι ℝ} (hpos : ∀ x : ι → ℝ, 0 ≤ ∑ i, x i * ∑ j, K i j * x j) (hKM : K * K = M) {ν : ℝ} (hν : 0 < ν) {u : ι → ℂ} (hu : IsMode M ν u) (i : ι) : ∑ j, (K i j : ℂ) * u j = ν * u i := by
  have real : ∀ w : ι → ℝ, (∀ i, ∑ j, K i j * w j = -ν * w i) → ∀ i, w i = 0 := fun w hw i => by
    have h1 := hpos w
    simp only [hw] at h1
    have h2 : ∑ i, w i * (-ν * w i) = -ν * ∑ i, w i ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h4 : ∑ i, w i ^ 2 = 0 := by rw [h2] at h1; nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h4 i (Finset.mem_univ i))
  set w : ι → ℂ := fun i => ∑ j, (K i j : ℂ) * u j - ν * u i with hw
  have hww : ∀ i, ∑ j, (K i j : ℂ) * w j = -(ν : ℂ) * w i := fun i => by
    have h1 : ∑ j, (K i j : ℂ) * ∑ l, (K j l : ℂ) * u l = (ν : ℂ) ^ 2 * u i := by
      rw [← hu i, ← hKM]
      simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j, (K i j : ℂ) * ((ν : ℂ) * u j) = ν * ∑ j, (K i j : ℂ) * u j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hw, mul_sub, Finset.sum_sub_distrib, h1, h2]
    ring
  have hre := real (fun i => (w i).re) fun i => by
    have h := congrArg Complex.re (hww i)
    simpa [Complex.re_sum] using h
  have him := real (fun i => (w i).im) fun i => by
    have h := congrArg Complex.im (hww i)
    simpa [Complex.im_sum] using h
  exact sub_eq_zero.1 (Complex.ext (hre i) (him i) : w i = 0)

/-- The same for a wave that costs nothing. -/
theorem mode_root_zero {K M : Matrix ι ι ℝ} (hK : ∀ i j, K i j = K j i) (hKM : K * K = M) {u : ι → ℂ} (hu : IsMode M 0 u) (i : ι) : ∑ j, (K i j : ℂ) * u j = 0 := by
  have real : ∀ v : ι → ℝ, (∀ i, ∑ j, K i j * ∑ l, K j l * v l = 0) → ∀ i, ∑ j, K i j * v j = 0 := fun v hv i => by
    have h1 : ∑ i, (∑ j, K i j * v j) ^ 2 = 0 := by
      have h2 : ∑ i, (∑ j, K i j * v j) ^ 2 = ∑ j, v j * ∑ i, K j i * ∑ l, K i l * v l := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hK i j]; ring
      rw [h2]; simp only [hv, mul_zero, Finset.sum_const_zero]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i (Finset.mem_univ i))
  have hw : ∀ i, ∑ j, (K i j : ℂ) * ∑ l, (K j l : ℂ) * u l = 0 := fun i => by
    have h := hu i
    rw [← hKM, Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul] at h
    rw [← h]
    simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hre := real (fun i => (u i).re) fun i => by
    have h := congrArg Complex.re (hw i)
    simpa [Complex.re_sum] using h
  have him := real (fun i => (u i).im) fun i => by
    have h := congrArg Complex.im (hw i)
    simpa [Complex.im_sum] using h
  refine Complex.ext ?_ ?_
  · simpa [Complex.re_sum] using hre i
  · simpa [Complex.im_sum] using him i

/-- The bell has no quantum to give. -/
theorem down_bell {ħ : ℝ} (hħ : ħ ≠ 0) (c : ℝ) {K : Matrix ι ι ℝ} (hK : ∀ i j, K i j = K j i) {ν : ℝ} {v : ι → ℂ} (hv : ∀ i, ∑ j, (K i j : ℂ) * v j = ν * v i) : Down ħ c ν v (bell ħ c K) = 0 := by
  have h : Down ħ c ν v = ∑ k, v k • Ann ħ c K k := by
    simp only [Down, Ann, Kx, Xv, Dv, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_smul, mul_assoc, ← hv i, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [hK i k]; ring
  rw [h]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ann_bell hħ c hK, smul_zero, Finset.sum_const_zero]

omit [DecidableEq ι] in
theorem bell_ne (ħ c : ℝ) (K : Matrix ι ι ℝ) : bell ħ c K ≠ 0 := fun h => by
  have h1 : ((Real.exp (bellE ħ c K 0) : ℝ) : ℂ) = 0 := congrFun (congrArg Subtype.val h) 0
  exact Real.exp_ne_zero _ (by exact_mod_cast h1)

/-- **Quanta put in one after another**, each with its frequency and its wave. -/
def ups (ħ c : ℝ) : List (ℝ × (ι → ℂ)) → Sm ι → Sm ι
  | [], F => F
  | p :: L, F => Up ħ c p.1 p.2 (ups ħ c L F)

/-- `m + 1` steps down of one wave bring `m` quanta to nothing. -/
theorem down_ups {ħ c μ : ℝ} {v : ι → ℂ} {F : Sm ι} (h : Down ħ c μ v F = 0) (L : List (ℝ × (ι → ℂ))) : (Down ħ c μ v ^ (L.length + 1)) (ups ħ c L F) = 0 := by
  induction L with
  | nil => simpa [ups] using h
  | cons p L ih =>
    have h1 := congrArg (fun S : Module.End ℂ (Sm ι) => S (ups ħ c L F)) (pow_comm (Down_Up ħ c μ p.1 v p.2) (L.length + 1))
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, ih, smul_zero, add_zero] at h1
    rw [List.length_cons, ups, h1, pow_succ', Module.End.mul_apply, ih, map_zero, map_zero]

/-- **All of them**: any list of quanta, of any waves of the springs, put on the bell gives a state that is not zero, with the energy `½ ħc tr K + ∑ ħω` and the sign `(−1)` to the number of quanta. -/
theorem all_levels {ħ c : ℝ} (hħ : 0 < ħ) (hc : 0 < c) {K M : Matrix ι ι ℝ} (hK : ∀ i j, K i j = K j i) (hpos : ∀ x : ι → ℝ, 0 ≤ ∑ i, x i * ∑ j, K i j * x j) (hKM : K * K = M)
    (L : List (ℝ × (ι → ℂ))) (hL : ∀ p ∈ L, 0 < p.1 ∧ IsMode M p.1 p.2 ∧ p.2 ≠ 0) :
    ups ħ c L (bell ħ c K) ≠ 0 ∧ Ham ħ c M (ups ħ c L (bell ħ c K)) = ((ħ * c * K.trace / 2 + (L.map fun p => ħ * (c * p.1)).sum : ℝ) : ℂ) • ups ħ c L (bell ħ c K) ∧
      Flip (ups ħ c L (bell ħ c K)) = (-1 : ℂ) ^ L.length • ups ħ c L (bell ħ c K) := by
  have hM : ∀ i j, M i j = M j i := fun i j => by
    rw [← hKM, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [hK i k, hK k j, mul_comm]
  induction L with
  | nil => exact ⟨bell_ne ħ c K, by simpa [ups] using ground_state hħ.ne' c hK hKM, by simpa [ups] using flip_bell ħ c K⟩
  | cons p L ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨hp, hu, h0⟩ := hL p List.mem_cons_self
    refine ⟨?_, ?_, ?_⟩
    · have hv : ∀ i, ∑ j, (K i j : ℂ) * conj (p.2 j) = p.1 * conj (p.2 i) := fun i => by
        have h := congrArg conj (mode_root hpos hKM hp hu i)
        simpa [map_sum] using h
      have hs : ∑ i, conj (p.2 i) * p.2 i ≠ 0 := by
        have e : ∑ i, conj (p.2 i) * p.2 i = ((∑ i, ‖p.2 i‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; exact Finset.sum_congr rfl fun i _ => by rw [← Complex.conj_mul']
        rw [e]
        intro h
        have h1 : ∑ i, ‖p.2 i‖ ^ 2 = 0 := by exact_mod_cast h
        exact h0 (funext fun i => by simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i (Finset.mem_univ i))
      have hk : (ħ : ℂ) * (c * (p.1 + p.1)) * ∑ i, conj (p.2 i) * p.2 i ≠ 0 := by
        refine mul_ne_zero ?_ hs
        have : ħ * (c * (p.1 + p.1)) ≠ 0 := by positivity
        exact_mod_cast this
      exact up_ne (Down_Up ħ c p.1 p.1 (fun i => conj (p.2 i)) p.2) hk i1 (down_ups (down_bell hħ.ne' c hK hv) L)
    · have h := congrArg (fun T : Module.End ℂ (Sm ι) => T (ups ħ c L (bell ħ c K))) (planck ħ c hM hu)
      simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at h
      rw [ups, h, i2, map_smul, ← add_smul]
      congr 1; rw [List.map_cons, List.sum_cons]; push_cast; ring
    · have h := congrArg (fun T : Module.End ℂ (Sm ι) => T (ups ħ c L (bell ħ c K))) (Flip_Up ħ c p.1 p.2)
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
      rw [ups, h, i3, map_smul, smul_smul, List.length_cons, pow_succ']

end RH.Oscillators

end
