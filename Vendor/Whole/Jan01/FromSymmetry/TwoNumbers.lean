import Vendor.Whole.Jan01.FromSymmetry.Turns

/-!
# The two numbers

* `half p q`: the half-turn in the plane of `p` and `q`. `mix y z c s t`: a turn in the plane of `y` and `z`.
* `Enough ε S`: what the set `S` of turns must contain. In `Groups.lean`, `enough_special`: all turns with determinant one, from three dimensions on, any signs. `enough_lorentz`: the turns of special relativity that keep the sign of time, from four on.
* **`two_numbers`**: a linear law kept by `S` is `α Ric + β R g`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FromSymmetry

open Finset Matrix RH.CascadeBoxes

variable {n : ℕ} {ε : Fin n → ℝ}

/-- `M` keeps the metric with the signs `ε`. -/
def Turn (ε : Fin n → ℝ) (M : Mat n) : Prop := Mᵀ * diagonal ε * M = diagonal ε

/-- **The law turns with the frame.** -/
def Kept (E : Alg n →ₗ[ℝ] Mat n) (M : Mat n) : Prop := ∀ R, E (pull M R) = Mᵀ * E R * M

/-- The half-turn in the plane of `p` and `q`. -/
def half (p q : Fin n) : Mat n := diagonal fun i => if i = p ∨ i = q then -1 else 1

/-- A turn in the plane of `y` and `z`. -/
def mix (y z : Fin n) (c s t : ℝ) : Mat n := Matrix.of fun p a =>
  if p = y then (if a = y then c else if a = z then s else 0) else if p = z then (if a = y then t else if a = z then c else 0) else if p = a then 1 else 0

/-- **Enough turns**: they keep the metric and its volume; for any two directions there is a half-turn that reverses one of them and not the other; for any two directions there is one slanted turn in their plane. -/
structure Enough (ε : Fin n → ℝ) (S : Set (Mat n)) : Prop where
  turn : ∀ M ∈ S, Turn ε M ∧ M.det = 1
  tell : ∀ a b, a ≠ b → ∃ p q, (p = a ∨ p = b) ∧ q ≠ a ∧ q ≠ b ∧ half p q ∈ S
  slant : ∀ y z, y ≠ z → ∃ c s t, c ≠ 0 ∧ s ≠ 0 ∧ mix y z c s t ∈ S

/-- Ricci's tensor with the signs `ε`; at `n = 4` it is `ricL`. -/
def ric (ε : Fin n → ℝ) (R : Cu n) : Mat n := Matrix.of fun b d => ∑ a, ε a * R a b a d

/-- The scalar curvature. -/
def scal (ε : Fin n → ℝ) (R : Cu n) : ℝ := ∑ b, ε b * ric ε R b b

theorem ric_four (ε : Fin 4 → ℝ) (R : Curv) (b d : Fin 4) : ric ε R.1 b d = (ricL ε R).1 b d := rfl

/-- The law with the numbers `α` and `β`. -/
def law (ε : Fin n → ℝ) (α β : ℝ) : Alg n →ₗ[ℝ] Mat n where
  toFun R := α • ric ε R.1 + (β * scal ε R.1) • diagonal ε
  map_add' R S := by
    have h : ric ε (R + S).1 = ric ε R.1 + ric ε S.1 := by
      ext b d; show ∑ a, ε a * (R.1 a b a d + S.1 a b a d) = ∑ a, ε a * R.1 a b a d + ∑ a, ε a * S.1 a b a d
      simp only [mul_add, sum_add_distrib]
    have h' : scal ε (R + S).1 = scal ε R.1 + scal ε S.1 := by simp only [scal, h, Matrix.add_apply, mul_add, sum_add_distrib]
    rw [h, h']; module
  map_smul' t R := by
    have h : ric ε (t • R).1 = t • ric ε R.1 := by
      ext b d; show ∑ a, ε a * (t * R.1 a b a d) = t * ∑ a, ε a * R.1 a b a d
      rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    have h' : scal ε (t • R).1 = t * scal ε R.1 := by
      simp only [scal, h, Matrix.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun a _ => by ring
    rw [h, h', RingHom.id_apply]; module

/-! ## How the turns act on directions -/

theorem tr_half (p q i : Fin n) : tr (half p q) (ax i) = (if i = p ∨ i = q then (-1 : ℝ) else 1) • ax i := by
  funext a
  simp only [tr, half, ax, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = a
  · subst h; simp
  · simp [h]

theorem tr_mix_y (y z : Fin n) (c s t : ℝ) (h : y ≠ z) : tr (mix y z c s t) (ax y) = c • ax y + s • ax z := by
  funext a
  simp only [tr, mix, ax, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
  by_cases h1 : a = y
  · subst h1; simp [Ne.symm h]
  · by_cases h2 : a = z
    · subst h2; simp [h, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem tr_mix_z (y z : Fin n) (c s t : ℝ) (h : y ≠ z) : tr (mix y z c s t) (ax z) = t • ax y + c • ax z := by
  funext a
  simp only [tr, mix, ax, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
  by_cases h1 : a = y
  · subst h1; simp [Ne.symm h]
  · by_cases h2 : a = z
    · subst h2; simp [h, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem tr_mix_o (y z : Fin n) (c s t : ℝ) {i : Fin n} (h1 : i ≠ y) (h2 : i ≠ z) : tr (mix y z c s t) (ax i) = ax i := by
  funext a
  simp only [tr, mix, ax, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, Matrix.of_apply, h1, h2, if_false]

/-- A column of the turn against a table. -/
theorem col_mix (y z : Fin n) (c s t : ℝ) (h : y ≠ z) (f : Fin n → ℝ) (a : Fin n) :
    ∑ p, mix y z c s t p a * f p = if a = y then c * f y + t * f z else if a = z then s * f y + c * f z else f a := by
  have e : ∀ p, mix y z c s t p a * f p = (if p = y then (if a = y then c else if a = z then s else 0) * f y else 0) + (if p = z then (if a = y then t else if a = z then c else 0) * f z else 0)
      + (if p = a then (if a = y then 0 else if a = z then 0 else f a) else 0) := fun p => by
    simp only [mix, Matrix.of_apply]
    by_cases h1 : p = y
    · subst h1; by_cases h2 : a = p
      · subst h2; simp [h]
      · simp [h, h2, Ne.symm h2]
    · by_cases h3 : p = z
      · subst h3; by_cases h2 : a = p
        · subst h2; simp [h1]
        · simp [h1, h2, Ne.symm h2]
      · by_cases h2 : p = a
        · subst h2; simp [h1, h3]
        · simp [h1, h2, h3]
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  by_cases h1 : a = y
  · simp [h1]
  · by_cases h2 : a = z
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem conj_apply (M N : Mat n) (a b : Fin n) : (Mᵀ * N * M) a b = ∑ p, M p a * ∑ q, M q b * N p q := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [Matrix.transpose_apply, Matrix.mul_apply]
  congr 1; exact sum_congr rfl fun q _ => mul_comm _ _

/-- The numbers of a slanted turn. -/
theorem slant_numbers (hε : ∀ a, ε a * ε a = 1) {y z : Fin n} (h : y ≠ z) {c s t : ℝ} (_ : s ≠ 0) (hc : c ≠ 0) (hT : Turn ε (mix y z c s t)) : t = -(s * ε y * ε z) ∧ c ^ 2 + s ^ 2 * (ε y * ε z) = 1 := by
  have e : ∀ a b, ((mix y z c s t)ᵀ * diagonal ε * mix y z c s t) a b = (diagonal ε : Mat n) a b := fun a b => by rw [show _ = _ from hT]
  have h1 := e y z
  have h2 := e z z
  rw [conj_apply] at h1 h2
  simp only [col_mix y z c s t h, diagonal_apply, h, Ne.symm h, if_true, if_false, mul_zero, zero_add, add_zero] at h1 h2
  have h3 : c * (s * ε y + t * ε z) = 0 := by linear_combination h1
  have h4 := (mul_eq_zero.1 h3).resolve_left hc
  have hz := hε z
  exact ⟨by linear_combination ε z * h4 - t * hz, by linear_combination ε z * h2 + (1 - c ^ 2) * hz⟩

/-! ## The values on one plane and on two -/

theorem S_half (p q x y : Fin n) : pull (half p q) (S (ax x) (ax y)) = S (ax x) (ax y) := by
  rw [pull_S, tr_half, tr_half]
  refine Subtype.ext (funext fun a => funext fun b => funext fun c => funext fun d => ?_)
  simp only [S, wd, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem X_half (p q x y z : Fin n) : pull (half p q) (X (ax x) (ax y) (ax z)) = ((if y = p ∨ y = q then (-1 : ℝ) else 1) * (if z = p ∨ z = q then (-1 : ℝ) else 1)) • X (ax x) (ax y) (ax z) := by
  rw [pull_X, tr_half, tr_half, tr_half]
  refine Subtype.ext (funext fun a => funext fun b => funext fun c => funext fun d => ?_)
  simp only [X, wd, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul]
  split_ifs <;> ring

theorem half_conj (p q : Fin n) (N : Mat n) (a b : Fin n) : ((half p q)ᵀ * N * half p q) a b = (if a = p ∨ a = q then (-1 : ℝ) else 1) * (if b = p ∨ b = q then (-1 : ℝ) else 1) * N a b := by
  rw [half, diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring

section Values

variable {Q : Set (Mat n)} {E : Alg n →ₗ[ℝ] Mat n}

/-- On one plane the law has no entry off the diagonal. -/
theorem S_off (hS : Enough ε Q) (hE : ∀ M ∈ Q, Kept E M) (x y : Fin n) {a b : Fin n} (hab : a ≠ b) : E (S (ax x) (ax y)) a b = 0 := by
  obtain ⟨p, q, hp, hqa, hqb, hm⟩ := hS.tell a b hab
  have h := congrFun (congrFun (hE _ hm (S (ax x) (ax y))) a) b
  rw [S_half, half_conj] at h
  rcases hp with rfl | rfl
  · rw [if_pos (Or.inl rfl), if_neg (by rintro (e | e); exacts [hab e.symm, hqb e.symm])] at h; linarith
  · rw [if_neg (by rintro (e | e); exacts [hab e, hqa e.symm]), if_pos (Or.inl rfl)] at h; linarith

/-- On two planes that share a direction it has no entry on the diagonal. -/
theorem X_diag (hS : Enough ε Q) (hE : ∀ M ∈ Q, Kept E M) (x : Fin n) {y z : Fin n} (hyz : y ≠ z) (a : Fin n) : E (X (ax x) (ax y) (ax z)) a a = 0 := by
  obtain ⟨p, q, hp, hqa, hqb, hm⟩ := hS.tell y z hyz
  have h := congrFun (congrFun (hE _ hm (X (ax x) (ax y) (ax z))) a) a
  rw [X_half, half_conj, map_smul, Matrix.smul_apply, smul_eq_mul] at h
  have e : (if a = p ∨ a = q then (-1 : ℝ) else 1) * (if a = p ∨ a = q then (-1 : ℝ) else 1) = 1 := by split_ifs <;> norm_num
  rw [e] at h
  rcases hp with rfl | rfl
  · rw [if_pos (Or.inl rfl), if_neg (by rintro (e | e); exacts [hyz e.symm, hqb e.symm])] at h; linarith
  · rw [if_neg (by rintro (e | e); exacts [hyz e, hqa e.symm]), if_pos (Or.inl rfl)] at h; linarith

theorem S_slant (x y z : Fin n → ℝ) (c s : ℝ) : S x (c • y + s • z) = c ^ 2 • S x y + (c * s) • X x y z + s ^ 2 • S x z := by
  refine Subtype.ext (funext fun a => funext fun b => funext fun c' => funext fun d => ?_)
  show _ = c ^ 2 * _ + (c * s) * _ + s ^ 2 * _
  simp only [S, X, wd, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-- The equation of a slanted turn on one plane. -/
theorem slant_eq (hE : ∀ M ∈ Q, Kept E M) {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {c s t : ℝ} (hm : mix y z c s t ∈ Q) (a b : Fin n) :
    c ^ 2 * E (S (ax x) (ax y)) a b + c * s * E (X (ax x) (ax y) (ax z)) a b + s ^ 2 * E (S (ax x) (ax z)) a b = ((mix y z c s t)ᵀ * E (S (ax x) (ax y)) * mix y z c s t) a b := by
  have h := congrFun (congrFun (hE _ hm (S (ax x) (ax y))) a) b
  rw [pull_S, tr_mix_y _ _ _ _ _ hyz, tr_mix_o _ _ _ _ _ hxy hxz, S_slant] at h
  simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
  exact h

/-- The value of the law at `a` on the plane of `x` and `y`. -/
def V (E : Alg n →ₗ[ℝ] Mat n) (x y a : Fin n) : ℝ := E (S (ax x) (ax y)) a a

theorem V_symm (x y a : Fin n) : V E x y a = V E y x a := by
  have : S (ax x) (ax y) = S (ax y) (ax x) := Subtype.ext (funext fun a => funext fun b => funext fun c => funext fun d => by simp only [S, wd]; ring)
  rw [V, V, this]

variable (hε : ∀ a, ε a * ε a = 1) (hS : Enough ε Q) (hE : ∀ M ∈ Q, Kept E M)
include hε hS hE

omit hε in
/-- The turned table of one plane. -/
theorem turned (x y : Fin n) {u v : Fin n} (_ : u ≠ v) (c s t : ℝ) (a b : Fin n) : ((mix u v c s t)ᵀ * E (S (ax x) (ax y)) * mix u v c s t) a b =
    ∑ p, mix u v c s t p a * (mix u v c s t p b * V E x y p) := by
  rw [conj_apply]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  rw [sum_eq_single p (fun q _ hq => by rw [S_off hS hE x y (Ne.symm hq), mul_zero]) (by simp)]; rfl

/-- Away from `y` and `z`: changing one direction of the plane. -/
theorem V_move {x y z a : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hay : a ≠ y) (haz : a ≠ z) : ε y * V E x y a = ε z * V E x z a := by
  by_cases hyz : y = z
  · rw [hyz]
  obtain ⟨c, s, t, hc, hs, hm⟩ := hS.slant y z hyz
  obtain ⟨-, h2⟩ := slant_numbers hε hyz hs hc (hS.turn _ hm).1
  have h := slant_eq hE hxy hxz hyz hm a a
  rw [X_diag hS hE x hyz, turned hS hE x y hyz, col_mix y z c s t hyz, if_neg hay, if_neg haz] at h
  have m : mix y z c s t a a = 1 := by simp [mix, hay, haz]
  rw [m] at h
  have h' : s ^ 2 * (V E x z a - ε y * ε z * V E x y a) = 0 := by
    have : c ^ 2 * V E x y a + c * s * 0 + s ^ 2 * V E x z a = 1 * V E x y a := h
    linear_combination this - V E x y a * h2
  have h3 := (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hs)
  linear_combination -ε z * h3 - ε y * V E x y a * hε z

/-- Exchange of the place and a direction. -/
theorem V_swap {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : V E x z y = V E x y z := by
  obtain ⟨c, s, t, hc, hs, hm⟩ := hS.slant y z hyz
  obtain ⟨h1, -⟩ := slant_numbers hε hyz hs hc (hS.turn _ hm).1
  have h := slant_eq hE hxy hxz hyz hm y y
  rw [X_diag hS hE x hyz, turned hS hE x y hyz, col_mix y z c s t hyz, if_pos rfl] at h
  have m1 : mix y z c s t y y = c := by simp [mix]
  have m2 : mix y z c s t z y = t := by simp [mix, Ne.symm hyz]
  rw [m1, m2] at h
  have t2 : t ^ 2 = s ^ 2 := by rw [h1]; linear_combination s ^ 2 * ε z ^ 2 * hε y + s ^ 2 * hε z
  have h' : s ^ 2 * (V E x z y - V E x y z) = 0 := by
    have : c ^ 2 * V E x y y + c * s * 0 + s ^ 2 * V E x z y = c * (c * V E x y y) + t * (t * V E x y z) := h
    linear_combination this + V E x y z * t2
  have h3 := (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hs)
  linarith

/-- The two directions of the plane itself. -/
theorem V_in {x y : Fin n} (hxy : x ≠ y) : ε y * V E x y x = ε x * V E x y y := by
  obtain ⟨c, s, t, hc, hs, hm⟩ := hS.slant x y hxy
  obtain ⟨h1, h2⟩ := slant_numbers hε hxy hs hc (hS.turn _ hm).1
  have h := congrFun (congrFun (hE _ hm (S (ax x) (ax y))) x) x
  have e : pull (mix x y c s t) (S (ax x) (ax y)) = S (ax x) (ax y) := by
    rw [pull_S, tr_mix_y _ _ _ _ _ hxy, tr_mix_z _ _ _ _ _ hxy]
    have d : c * c - s * t = 1 := by rw [h1]; linear_combination h2
    have w : ∀ a b, wd (c • ax x + s • ax y) (t • ax x + c • ax y) a b = wd (ax x) (ax y) a b := fun a b => by
      simp only [wd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (ax x a * ax y b - ax x b * ax y a) * d
    exact Subtype.ext (funext fun a => funext fun b => funext fun c => funext fun d => by show wd _ _ a b * wd _ _ c d = _; rw [w, w]; rfl)
  rw [e, turned hS hE x y hxy, col_mix x y c s t hxy, if_pos rfl] at h
  have m1 : mix x y c s t x x = c := by simp [mix]
  have m2 : mix x y c s t y x = t := by simp [mix, Ne.symm hxy]
  rw [m1, m2] at h
  have t2 : t ^ 2 = s ^ 2 := by rw [h1]; linear_combination s ^ 2 * ε y ^ 2 * hε x + s ^ 2 * hε y
  have h' : s ^ 2 * (ε x * ε y * V E x y x - V E x y y) = 0 := by
    have : V E x y x = c * (c * V E x y x) + t * (t * V E x y y) := h
    linear_combination this + V E x y y * t2 + V E x y x * h2
  have h3 := (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hs)
  linear_combination ε x * h3 - ε y * V E x y x * hε x

/-- **All values from two numbers.** -/
theorem V_two (h3 : 3 ≤ n) : ∃ A B : ℝ, (∀ x y, x ≠ y → V E x y x = ε y * A) ∧ ∀ w x y, w ≠ x → w ≠ y → x ≠ y → V E x y w = ε w * ε x * ε y * B := by
  have i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨i, j, k, hij, hik, hjk⟩ : ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp, by simp⟩
  -- the first number
  have g1 : ∀ x y z, x ≠ y → x ≠ z → ε y * V E x y x = ε z * V E x z x := fun x y z hxy hxz => V_move hε hS hE hxy hxz hxy hxz
  have g2 : ∀ x y, x ≠ y → ε y * V E x y x = ε x * V E y x y := fun x y hxy => by rw [V_in hε hS hE hxy, V_symm x y y]
  have gA : ∀ x y, x ≠ y → ε y * V E x y x = ε j * V E i j i := fun x y hxy => by
    by_cases hx : x = i
    · subst hx; exact g1 _ _ _ hxy hij
    · rw [g1 x y i hxy hx, g2 x i hx]; exact g1 _ _ _ (Ne.symm hx) hij
  -- the second number
  obtain ⟨h, hh⟩ : ∃ h : Fin n → Fin n → Fin n → ℝ, h = fun w x y => ε w * ε x * ε y * V E x y w := ⟨_, rfl⟩
  have s1 : ∀ w x y, h w x y = h w y x := fun w x y => by simp only [hh]; rw [V_symm x y w]; ring
  have s2 : ∀ w x y, w ≠ x → w ≠ y → x ≠ y → h w x y = h y x w := fun w x y h1 h2 h3 => by
    simp only [hh]; rw [V_swap hε hS hE (Ne.symm h1) h3 h2]; ring
  have r : ∀ w x y z, w ≠ x → w ≠ y → x ≠ y → w ≠ z → x ≠ z → h w x y = h w x z := fun w x y z h1 h2 h3 h4 h5 => by
    simp only [hh]; linear_combination ε w * ε x * V_move hε hS hE h3 h5 h2 h4
  have s3 : ∀ w x y, w ≠ x → w ≠ y → x ≠ y → h w x y = h x w y := fun w x y h1 h2 h3 => by
    rw [s1 w x y, s2 w y x h2 h1 (Ne.symm h3), s1 x y w]
  -- bring `i`, then `j`, then `k` into place
  have c3 : ∀ y, i ≠ y → j ≠ y → h i j y = h i j k := fun y h1 h2 => r i j y k hij h1 h2 hik hjk
  have c2 : ∀ x y, i ≠ x → i ≠ y → x ≠ y → h i x y = h i j k := fun x y h1 h2 h3 => by
    by_cases hx : x = j
    · subst hx; exact c3 y h2 h3
    · by_cases hy : y = j
      · subst hy; rw [s1]; exact c3 x h1 (Ne.symm h3)
      · rw [r i x y j h1 h2 h3 hij hx, s1]; exact c3 x h1 (Ne.symm hx)
  have c1 : ∀ w x y, w ≠ x → w ≠ y → x ≠ y → h w x y = h i j k := fun w x y h1 h2 h3 => by
    by_cases hw : w = i
    · subst hw; exact c2 x y h1 h2 h3
    · by_cases hx : x = i
      · subst hx; rw [s3 w x y h1 h2 h3]; exact c2 w y (Ne.symm h1) h3 h2
      · by_cases hy : y = i
        · subst hy; rw [s2 w x y h1 h2 h3]; exact c2 x w (Ne.symm h3) (Ne.symm h2) (Ne.symm h1)
        · rw [r w x y i h1 h2 h3 hw hx, s2 w x i h1 hw hx]; exact c2 x w (Ne.symm hx) (Ne.symm hw) (Ne.symm h1)
  refine ⟨ε j * V E i j i, h i j k, fun x y hxy => ?_, fun w x y h1 h2 h3 => ?_⟩
  · rw [← gA x y hxy]; linear_combination -V E x y x * hε y
  · rw [← c1 w x y h1 h2 h3]; simp only [hh]
    have : ε w * ε x * ε y * (ε w * ε x * ε y) = 1 := by
      linear_combination ε x ^ 2 * ε y ^ 2 * hε w + ε y ^ 2 * hε x + hε y
    linear_combination -V E x y w * this

/-- On two planes that share `x`. -/
theorem X_val {A B : ℝ} (hA : ∀ x y, x ≠ y → V E x y x = ε y * A) (hB : ∀ w x y, w ≠ x → w ≠ y → x ≠ y → V E x y w = ε w * ε x * ε y * B) {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (a b : Fin n) :
    E (X (ax x) (ax y) (ax z)) a b = ε x * (A - B) * (ax y a * ax z b + ax z a * ax y b) := by
  by_cases hab : a = b
  · subst hab; rw [X_diag hS hE x hyz]
    have : ax y a * ax z a = 0 := by
      simp only [ax]; by_cases h : y = a
      · rw [if_neg (show ¬z = a from fun e => hyz (h.trans e.symm)), mul_zero]
      · rw [if_neg h, zero_mul]
    linear_combination -2 * ε x * (A - B) * this
  obtain ⟨c, s, t, hc, hs, hm⟩ := hS.slant y z hyz
  obtain ⟨h1, -⟩ := slant_numbers hε hyz hs hc (hS.turn _ hm).1
  have h := slant_eq hE hxy hxz hyz hm a b
  rw [S_off hS hE x y hab, S_off hS hE x z hab, turned hS hE x y hyz, col_mix y z c s t hyz] at h
  have v1 : V E x y y = ε x * A := by rw [V_symm]; exact hA y x (Ne.symm hxy)
  have v2 := hB z x y (Ne.symm hxz) (Ne.symm hyz) hxy
  have my : ∀ b, mix y z c s t y b = if b = y then c else if b = z then s else 0 := fun b => by simp [mix]
  have mz : ∀ b, mix y z c s t z b = if b = y then t else if b = z then c else 0 := fun b => by simp [mix, Ne.symm hyz]
  rw [my, mz, v1, v2] at h
  have cs : c * s ≠ 0 := mul_ne_zero hc hs
  refine mul_left_cancel₀ cs ?_
  have mo : a ≠ y → a ≠ z → mix y z c s t a b = 0 := fun h1 h2 => by simp [mix, h1, h2, hab]
  have hy := hε y; have hz := hε z
  by_cases a1 : a = y
  · subst a1
    rw [if_pos rfl, if_neg (Ne.symm hab), if_neg (Ne.symm hab)] at h
    by_cases b1 : b = z
    · subst b1; rw [if_pos rfl, if_pos rfl, h1] at h; simp only [ax, if_true, if_neg hyz, if_neg (Ne.symm hyz)]
      linear_combination h - c * s * ε x * B * ε b ^ 2 * hy - c * s * ε x * B * hz
    · rw [if_neg b1, if_neg b1] at h; simp only [ax, if_neg (Ne.symm b1), if_neg hab]; linear_combination h
  · by_cases a2 : a = z
    · subst a2
      rw [if_neg a1, if_pos rfl, if_neg (Ne.symm hab), if_neg (Ne.symm hab)] at h
      by_cases b1 : b = y
      · subst b1; rw [if_pos rfl, if_pos rfl, h1] at h; simp only [ax, if_true, if_neg hyz, if_neg hab]
        linear_combination h - c * s * ε x * B * ε a ^ 2 * hy - c * s * ε x * B * hz
      · rw [if_neg b1, if_neg b1] at h; simp only [ax, if_neg (Ne.symm b1), if_neg hab]; linear_combination h
    · rw [if_neg a1, if_neg a2, mo a1 a2] at h
      simp only [ax, if_neg (Ne.symm a1), if_neg (Ne.symm a2)]; linear_combination h

end Values

/-! ## Ricci's tensor of directions -/

theorem ric_planes (u v w z : Fin n → ℝ) (b d : Fin n) : ∑ a, ε a * (wd u v a b * wd w z a d) =
    (∑ a, ε a * (u a * w a)) * (v b * z d) - (∑ a, ε a * (u a * z a)) * (v b * w d) - (∑ a, ε a * (v a * w a)) * (u b * z d) + (∑ a, ε a * (v a * z a)) * (u b * w d) := by
  simp only [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by simp only [wd]; ring

theorem ax_ax (i j : Fin n) : ∑ a, ε a * (ax i a * ax j a) = if i = j then ε i else 0 := by
  by_cases h : i = j
  · subst h; simp [ax]
  · rw [if_neg h]; exact sum_eq_zero fun a _ => by
      simp only [ax]; by_cases e : i = a
      · rw [if_neg (show ¬j = a from fun e' => h (e.trans e'.symm))]; ring
      · rw [if_neg e]; ring

theorem ric_S {x y : Fin n} (h : x ≠ y) (b d : Fin n) : ric ε (S (ax x) (ax y)).1 b d = ε x * (ax y b * ax y d) + ε y * (ax x b * ax x d) := by
  show ∑ a, ε a * (wd (ax x) (ax y) a b * wd (ax x) (ax y) a d) = _
  rw [ric_planes]; simp only [ax_ax, h, Ne.symm h, if_true, if_false]; ring

theorem ric_X {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (b d : Fin n) : ric ε (X (ax x) (ax y) (ax z)).1 b d = ε x * (ax y b * ax z d + ax z b * ax y d) := by
  show ∑ a, ε a * (wd (ax x) (ax y) a b * wd (ax x) (ax z) a d + wd (ax x) (ax z) a b * wd (ax x) (ax y) a d) = _
  simp only [mul_add, sum_add_distrib]
  rw [ric_planes, ric_planes]; simp only [ax_ax, hxy, Ne.symm hxy, hxz, Ne.symm hxz, hyz, Ne.symm hyz, if_true, if_false]; ring

theorem ax_sq (ε : Fin n → ℝ) (x y : Fin n) : ∑ b, ε b * (ax x b * ax y b) = if x = y then ε x else 0 := ax_ax x y

theorem scal_S {x y : Fin n} (h : x ≠ y) : scal ε (S (ax x) (ax y)).1 = 2 * (ε x * ε y) := by
  have e : ∀ b, ε b * ric ε (S (ax x) (ax y)).1 b b = ε x * (ε b * (ax y b * ax y b)) + ε y * (ε b * (ax x b * ax x b)) := fun b => by rw [ric_S h]; ring
  simp only [scal, e, sum_add_distrib, ← mul_sum, ax_ax, if_true]; ring

theorem scal_X {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : scal ε (X (ax x) (ax y) (ax z)).1 = 0 := by
  have e : ∀ b, ε b * ric ε (X (ax x) (ax y) (ax z)).1 b b = 2 * ε x * (ε b * (ax y b * ax z b)) := fun b => by rw [ric_X hxy hxz hyz]; ring
  simp only [scal, e, ← mul_sum, ax_ax, if_neg hyz, mul_zero]

/-! ## The curvatures of four different directions -/

theorem X_slant (x x' y z : Fin n → ℝ) (c s : ℝ) : X (c • x + s • x') y z = c ^ 2 • X x y z + (c * s) • G x y x' z + s ^ 2 • X x' y z := by
  refine Subtype.ext (funext fun a => funext fun b => funext fun c' => funext fun d => ?_)
  show _ = c ^ 2 * _ + (c * s) * _ + s ^ 2 * _
  simp only [X, G, GT, wd, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

theorem G_reduce (i j k l : Fin n) :
    G (ax i) (ax j) (ax i) (ax j) = (4 : ℝ) • S (ax i) (ax j) ∧ G (ax i) (ax j) (ax i) (ax l) = (2 : ℝ) • X (ax i) (ax j) (ax l) ∧ G (ax i) (ax j) (ax k) (ax j) = (2 : ℝ) • X (ax j) (ax i) (ax k)
    ∧ G (ax i) (ax i) (ax k) (ax l) = (-1 : ℝ) • X (ax i) (ax l) (ax k) ∧ G (ax i) (ax j) (ax k) (ax i) = (-1 : ℝ) • X (ax i) (ax j) (ax k) ∧ G (ax i) (ax j) (ax j) (ax l) = (-1 : ℝ) • X (ax j) (ax i) (ax l) ∧ G (ax i) (ax j) (ax k) (ax k) = (-1 : ℝ) • X (ax k) (ax i) (ax j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine Subtype.ext (funext fun a => funext fun b => funext fun c' => funext fun d => ?_)
  all_goals
    first
    | (show _ = (4 : ℝ) * _; simp only [S, G, GT, wd]; ring)
    | (show _ = (2 : ℝ) * _; simp only [X, G, GT, wd]; ring)
    | (show _ = (-1 : ℝ) * _; simp only [X, G, GT, wd]; ring)

theorem X_same (x y : Fin n → ℝ) : X x y y = (2 : ℝ) • S x y := by
  refine Subtype.ext (funext fun a => funext fun b => funext fun c' => funext fun d => ?_)
  show _ = (2 : ℝ) * _; simp only [X, S]; ring

theorem X_zero (x y : Fin n → ℝ) : X x x y = 0 ∧ X x y x = 0 := by
  constructor <;> refine Subtype.ext (funext fun a => funext fun b => funext fun c' => funext fun d => ?_) <;> show _ = (0 : ℝ) <;> simp only [X, wd] <;> ring

theorem S_zero (x : Fin n → ℝ) : S x x = 0 := by
  refine Subtype.ext (funext fun a => funext fun b => funext fun c' => funext fun d => ?_)
  show _ = (0 : ℝ); simp only [S, wd]; ring

/-- **A law that turns with the frame has two numbers in it.** Let `E` be linear in the curvature, with no symmetry asked of its two indices and no conservation, and kept by enough turns. From three dimensions on, with any signs of the metric, `E = α Ric + β R g`. -/
theorem two_numbers (h3 : 3 ≤ n) (hε : ∀ a, ε a * ε a = 1) {Q : Set (Mat n)} (hS : Enough ε Q) (E : Alg n →ₗ[ℝ] Mat n) (hE : ∀ M ∈ Q, Kept E M) : ∃ α β : ℝ, ∀ R : Alg n, E R = α • ric ε R.1 + (β * scal ε R.1) • diagonal ε := by
  obtain ⟨A, B, hA, hB⟩ := V_two hε hS hE h3
  refine ⟨A - B, B / 2, fun R => ?_⟩
  have hX := @X_val n ε Q E hε hS hE A B hA hB
  suffices E = law ε (A - B) (B / 2) from congrArg (fun F : Alg n →ₗ[ℝ] Mat n => F R) this
  have lv : ∀ R : Alg n, ∀ a b, law ε (A - B) (B / 2) R a b = (A - B) * ric ε R.1 a b + B / 2 * scal ε R.1 * (diagonal ε : Mat n) a b := fun R a b => rfl
  -- one plane
  have pS : ∀ x y, E (S (ax x) (ax y)) = law ε (A - B) (B / 2) (S (ax x) (ax y)) := fun x y => by
    by_cases hxy : x = y
    · subst hxy; rw [S_zero, map_zero, map_zero]
    ext a b
    rw [lv, ric_S hxy, scal_S hxy]
    by_cases hab : a = b
    · subst hab
      rw [diagonal_apply_eq]
      show V E x y a = _
      by_cases h1 : a = x
      · subst h1; rw [hA a y hxy]; simp only [ax, if_true, if_neg (Ne.symm hxy)]; linear_combination -B * ε y * hε a
      · by_cases h2 : a = y
        · subst h2; rw [V_symm, hA a x (Ne.symm hxy)]; simp only [ax, if_true, if_neg hxy]; linear_combination -B * ε x * hε a
        · rw [hB a x y h1 h2 hxy]; simp only [ax, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; ring
    · rw [S_off hS hE x y hab, diagonal_apply_ne _ hab]
      have o : ∀ i : Fin n, ax i a * ax i b = 0 := fun i => by
        simp only [ax]; by_cases e : i = a
        · rw [if_neg (show ¬i = b from fun e' => hab (e.symm.trans e')), mul_zero]
        · rw [if_neg e, zero_mul]
      rw [o, o]; ring
  -- two planes that share a direction
  have pX : ∀ x y z, E (X (ax x) (ax y) (ax z)) = law ε (A - B) (B / 2) (X (ax x) (ax y) (ax z)) := fun x y z => by
    by_cases hyz : y = z
    · subst hyz; rw [X_same, map_smul, map_smul, pS]
    by_cases hxy : x = y
    · subst hxy; rw [(X_zero _ _).1, map_zero, map_zero]
    by_cases hxz : x = z
    · subst hxz; rw [(X_zero _ _).2, map_zero, map_zero]
    ext a b
    rw [hX hxy hxz hyz, lv, ric_X hxy hxz hyz, scal_X hxy hxz hyz]; ring
  refine ext_G fun i j k l => ?_
  have q := G_reduce i j k l
  by_cases ik : i = k
  · subst ik; rw [q.2.1, map_smul, map_smul, pX]
  by_cases jl : j = l
  · subst jl; rw [q.2.2.1, map_smul, map_smul, pX]
  by_cases ij : i = j
  · subst ij; rw [q.2.2.2.1, map_smul, map_smul, pX]
  by_cases il : i = l
  · subst il; rw [q.2.2.2.2.1, map_smul, map_smul, pX]
  by_cases jk : j = k
  · subst jk; rw [q.2.2.2.2.2.1, map_smul, map_smul, pX]
  by_cases kl : k = l
  · subst kl; rw [q.2.2.2.2.2.2, map_smul, map_smul, pX]
  -- four different directions: a slanted turn of the shared direction
  obtain ⟨c, s, t, hc, hs, hm⟩ := hS.slant i k ik
  obtain ⟨-, h2⟩ := slant_numbers hε ik hs hc (hS.turn _ hm).1
  have h := hE _ hm (X (ax i) (ax j) (ax l))
  rw [pull_X, tr_mix_y _ _ _ _ _ ik, tr_mix_o _ _ _ _ _ (Ne.symm ij) jk, tr_mix_o _ _ _ _ _ (Ne.symm il) (Ne.symm kl), X_slant] at h
  simp only [map_add, map_smul] at h
  have zero : E (G (ax i) (ax j) (ax k) (ax l)) = 0 := by
    ext a b
    have hab := congrFun (congrFun h a) b
    have fix : ((mix i k c s t)ᵀ * E (X (ax i) (ax j) (ax l)) * mix i k c s t) a b = E (X (ax i) (ax j) (ax l)) a b := by
      rw [conj_apply]
      have e1 : ∀ p, ∑ q, mix i k c s t q b * E (X (ax i) (ax j) (ax l)) p q = E (X (ax i) (ax j) (ax l)) p b := fun p => by
        have z1 : E (X (ax i) (ax j) (ax l)) p i = 0 := by rw [hX ij il jl]; simp [ax, Ne.symm ij, Ne.symm il]
        have z2 : E (X (ax i) (ax j) (ax l)) p k = 0 := by rw [hX ij il jl]; simp [ax, jk, Ne.symm kl]
        rw [col_mix i k c s t ik]
        by_cases b1 : b = i
        · subst b1; rw [if_pos rfl, z1, z2]; ring
        · by_cases b2 : b = k
          · subst b2; rw [if_neg b1, if_pos rfl, z1, z2]; ring
          · rw [if_neg b1, if_neg b2]
      simp only [e1]
      have z1 : E (X (ax i) (ax j) (ax l)) i b = 0 := by rw [hX ij il jl]; simp [ax, Ne.symm ij, Ne.symm il]
      have z2 : E (X (ax i) (ax j) (ax l)) k b = 0 := by rw [hX ij il jl]; simp [ax, jk, Ne.symm kl]
      rw [col_mix i k c s t ik]
      by_cases b1 : a = i
      · subst b1; rw [if_pos rfl, z1, z2]; ring
      · by_cases b2 : a = k
        · subst b2; rw [if_neg b1, if_pos rfl, z1, z2]; ring
        · rw [if_neg b1, if_neg b2]
    rw [fix] at hab
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hab
    rw [hX ij il jl, hX (Ne.symm jk) kl jl] at hab
    refine (mul_eq_zero.1 (?_ : c * s * E (G (ax i) (ax j) (ax k) (ax l)) a b = 0)).resolve_left (mul_ne_zero hc hs)
    linear_combination hab - ε i * (A - B) * (ax j a * ax l b + ax l a * ax j b) * h2 + s ^ 2 * ε k * (A - B) * (ax j a * ax l b + ax l a * ax j b) * hε i
  rw [zero]
  have rz : ric ε (G (ax i) (ax j) (ax k) (ax l)).1 = 0 := by
    ext b d
    show ∑ a, ε a * (wd (ax i) (ax j) a b * wd (ax k) (ax l) a d + wd (ax k) (ax l) a b * wd (ax i) (ax j) a d + wd (ax i) (ax l) a b * wd (ax k) (ax j) a d + wd (ax k) (ax j) a b * wd (ax i) (ax l) a d) = 0
    simp only [mul_add, sum_add_distrib]
    rw [ric_planes, ric_planes, ric_planes, ric_planes]
    simp only [ax_ax, ik, jl, ij, il, jk, kl, Ne.symm ik, Ne.symm jl, Ne.symm ij, Ne.symm il, Ne.symm jk, Ne.symm kl, if_false]; ring
  ext a b
  rw [lv, scal, rz]; simp

end RH.FromSymmetry
