import Vendor.Whole.Jan01.FoldedLight.Waves

/-!
# Gluons are folded light

Tom, 2027-01-01: "its folded light", "gluons gluons".

`A` is any lattice and `u`, `v` two of its steps, the walls of a box. An `SU(3)` field with one unit of flux through the plane of `u` and `v` is a field of matrices `X` with `X (x + u) = C X x C⁻¹` and
`X (x + v) = S X x S⁻¹`, `C` the clock and `S` the shift (`IsGlue`). Light on the box three times as wide in both is a field of numbers with the periods `3u` and `3v` (`IsLight`). Nothing else is asked of the lattice or
of the box: other periods, in time or along other sides, go along with the fold, because it commutes with every step.

* **`fold`**, `spread`: the one from the other. `spread_fold`, `fold_spread`: nothing is lost either way. `fold_step`: it commutes with every step of the lattice, so with every sum of steps.
* **`folded_light`**: so the matrix field is a wave of the lattice with the level `E` exactly if the light is.
* **`colourless_iff`**: the matrix has no trace, so it is a field of gluons, exactly if the light adds to nothing over the nine places that are folded on one.
* **`fold_size`**: the size of the matrix is a third of the sum of the squares of the light over those nine places. So the free energy of the gluons is that of the light.
* **`fold_mul`**: the product of two matrix fields is the fold of `star f g`; `plain_mul`: the product of the light is the same sum without the phase `ph`, a third of a turn. That phase is all that tells gluons from light.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FoldedLight

open Finset Matrix RH.CrystalStep RH.WallFlux RH.HeckeGauge
open scoped ComplexConjugate

variable {A : Type*} [AddCommGroup A] (u v : A)

/-- The step across the walls, `y.re` times `u` and `y.im` times `v`. -/
def tr (y : F9) : A := y.re.val • u + y.im.val • v

/-- Light on the box three times as wide. -/
def IsLight (f : A → ℂ) : Prop := (∀ x, f (x + 3 • u) = f x) ∧ ∀ x, f (x + 3 • v) = f x

/-- A matrix field with one unit of flux through the plane of `u` and `v`. -/
def IsGlue (X : A → M3) : Prop := (∀ x, X (x + u) = clock * X x * clockᴴ) ∧ ∀ x, X (x + v) = shift * X x * shiftᴴ

variable {u v}

theorem light_mod {f : A → ℂ} {w : A} (h : ∀ x, f (x + 3 • w) = f x) (n : ℕ) (x : A) : f (x + n • w) = f (x + (n % 3) • w) := by
  have h1 : ∀ k : ℕ, ∀ x, f (x + (3 * k) • w) = f x := fun k => by
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [show (3 * (k + 1)) • w = (3 * k) • w + 3 • w by rw [← add_smul]; ring_nf, ← add_assoc, h, ih]
  conv_lhs => rw [← Nat.mod_add_div n 3, add_smul, ← add_assoc, h1]

theorem light_tr {f : A → ℂ} (h : IsLight u v f) (y z : F9) (x : A) : f (x + tr u v (y + z)) = f (x + tr u v y + tr u v z) := by
  unfold tr
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, ZMod.val_add, ZMod.val_add]
  have e1 : x + (((y.re.val + z.re.val) % 3) • u + ((y.im.val + z.im.val) % 3) • v) = x + ((y.im.val + z.im.val) % 3) • v + ((y.re.val + z.re.val) % 3) • u := by abel
  have e2 : x + (y.re.val • u + y.im.val • v) + (z.re.val • u + z.im.val • v) = x + (y.re.val + z.re.val) • u + (y.im.val + z.im.val) • v := by rw [add_smul, add_smul]; abel
  have e3 : x + (y.re.val + z.re.val) • u + ((y.im.val + z.im.val) % 3) • v = x + ((y.im.val + z.im.val) % 3) • v + (y.re.val + z.re.val) • u := by abel
  rw [e1, ← light_mod h.1, e2, light_mod h.2, e3]

theorem tr_zero : tr u v 0 = 0 := by unfold tr; simp
theorem tr_u : tr u v (mv 0) = u := by
  unfold tr
  have h1 : (mv 0).re.val = 1 := rfl
  have h2 : (mv 0).im.val = 0 := rfl
  rw [h1, h2]; simp
theorem tr_v : tr u v (mv 2) = v := by
  unfold tr
  have h1 : (mv 2).re.val = 0 := rfl
  have h2 : (mv 2).im.val = 1 := rfl
  rw [h1, h2]; simp

/-! ## The nine parts -/

theorem wave_sum (c : F9) : ∑ y, wave c y = if c = 0 then 9 else 0 := by
  by_cases h : c = 0
  · rw [if_pos h, h]
    have : ∀ y, wave 0 y = 1 := fun y => by rw [wave_apply]; simp [wedge]
    simp only [this]; rw [sum_const, card_univ, card_F9]; norm_num
  · rw [if_neg h]; exact sum_all (wave_primitive h)

theorem wave_sub (c d y : F9) : wave d y * wave c (-y) = wave (d - c) y := by
  rw [wave_apply, wave_apply, wave_apply, ← om_val]
  congr 2
  simp only [wedge, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]; ring

theorem wave_flip (c y : F9) : wave c (-y) = wave y c := by
  rw [wave_apply, wave_apply]
  congr 2
  simp only [wedge, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring

variable (u v)

/-- The part of the light that turns as the gluon `c` does across the walls. -/
def part (c : F9) (f : A → ℂ) (x : A) : ℂ := (1 / 9) * ∑ y, wave c (-y) * f (x + tr u v y)

variable {u v}

theorem part_tr {f : A → ℂ} (h : IsLight u v f) (c z : F9) (x : A) : part u v c f (x + tr u v z) = wave c z * part u v c f x := by
  unfold part
  have h1 : ∀ y, wave c (-y) * f (x + tr u v z + tr u v y) = wave c z * (wave c (-(z + y)) * f (x + tr u v (z + y))) := fun y => by
    rw [light_tr h, ← mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; abel
  simp only [h1]
  have h2 : ∑ y, wave c (-(z + y)) * f (x + tr u v (z + y)) = ∑ y, wave c (-y) * f (x + tr u v y) := Equiv.sum_comp (Equiv.addLeft z) fun y => wave c (-y) * f (x + tr u v y)
  rw [← mul_sum, h2]; ring

/-- **The light is the sum of its nine parts.** -/
theorem sum_part (f : A → ℂ) (x : A) : ∑ c, part u v c f x = f x := by
  unfold part
  rw [← mul_sum, sum_comm]
  have h1 : ∀ y, ∑ c, wave c (-y) * f (x + tr u v y) = (if y = 0 then 9 else 0) * f (x + tr u v y) := fun y => by
    rw [← sum_mul]; congr 1; simp only [wave_flip]; exact wave_sum y
  simp only [h1, ite_mul, zero_mul]
  rw [sum_ite_eq' univ (0 : F9), if_pos (mem_univ _), tr_zero, add_zero]; ring

variable (u v)

/-- **The fold**: nine places of the light on one matrix. -/
def fold (f : A → ℂ) (x : A) : M3 := E9 fun c => part u v c f x

/-- The light that a matrix field is the fold of. -/
def spread (X : A → M3) (x : A) : ℂ := ∑ c, E9.symm (X x) c

variable {u v}

/-- **Folded light is an `SU(3)` field with flux.** -/
theorem fold_glue {f : A → ℂ} (h : IsLight u v f) : IsGlue u v (fold u v f) := by
  have key : ∀ i x, fold u v f (x + tr u v (mv i)) = Wm i * fold u v f x * (Wm i)ᴴ := fun i x => by
    unfold fold
    rw [E9_apply, E9_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [part_tr h, Matrix.mul_smul, Matrix.smul_mul, link_gl, smul_smul, mul_comm]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have := key 0 x; rwa [tr_u] at this
  · have := key 2 x; rwa [tr_v] at this

/-- **Nothing is lost in the fold.** -/
theorem spread_fold (f : A → ℂ) : spread (fold u v f) = f := funext fun x => by
  unfold spread fold; simp only [LinearEquiv.symm_apply_apply]; exact sum_part f x

/-- The parts of a matrix field turn across the walls. -/
theorem glue_wall {X : A → M3} {w : A} {i : Fin 4} (h : ∀ x, X (x + w) = Wm i * X x * (Wm i)ᴴ) (x : A) (c : F9) : E9.symm (X (x + w)) c = wave c (mv i) * E9.symm (X x) c := by
  have h1 : X (x + w) = E9 fun c => wave c (mv i) * E9.symm (X x) c := by
    rw [h, E9_apply]
    conv_lhs => rw [← E9.apply_symm_apply (X x), E9_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, link_gl, smul_smul, mul_comm]
  rw [h1, LinearEquiv.symm_apply_apply]

theorem glue_steps {X : A → M3} {w : A} {i : Fin 4} (h : ∀ x, X (x + w) = Wm i * X x * (Wm i)ᴴ) (n : ℕ) (x : A) (c : F9) : E9.symm (X (x + n • w)) c = wave c (mv i) ^ n * E9.symm (X x) c := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_smul, one_smul, ← add_assoc, glue_wall h, ih, pow_succ]; ring

theorem wave_walls (c y : F9) : wave c (mv 0) ^ y.re.val * wave c (mv 2) ^ y.im.val = wave c y := by
  rw [wave_apply, wave_apply, wave_apply, ← pow_mul, ← pow_mul, ← pow_add, pow_eq_pow_mod _ om_cube]
  have key : ∀ c y : F9, ((wedge (mv 0) c).val * y.re.val + (wedge (mv 2) c).val * y.im.val) % 3 = (wedge y c).val := by decide
  rw [key]

theorem glue_tr {X : A → M3} (h : IsGlue u v X) (y c : F9) (x : A) : E9.symm (X (x + tr u v y)) c = wave c y * E9.symm (X x) c := by
  have h0 : ∀ x, X (x + u) = Wm 0 * X x * (Wm 0)ᴴ := h.1
  have h2 : ∀ x, X (x + v) = Wm 2 * X x * (Wm 2)ᴴ := h.2
  unfold tr
  rw [← add_assoc, glue_steps h2, glue_steps h0, ← mul_assoc, mul_comm (wave c (mv 2) ^ _), wave_walls]

/-- **What a matrix field spreads to is light on the wide box.** -/
theorem spread_light {X : A → M3} (h : IsGlue u v X) : IsLight u v (spread X) := by
  have cube : ∀ c i, wave c (mv i) ^ 3 = 1 := fun c i => by rw [wave_apply, ← pow_mul, mul_comm, pow_mul, om_cube, one_pow]
  have h0 : ∀ x, X (x + u) = Wm 0 * X x * (Wm 0)ᴴ := h.1
  have h2 : ∀ x, X (x + v) = Wm 2 * X x * (Wm 2)ᴴ := h.2
  refine ⟨fun x => sum_congr rfl fun c _ => ?_, fun x => sum_congr rfl fun c _ => ?_⟩
  · rw [glue_steps h0, cube, one_mul]
  · rw [glue_steps h2, cube, one_mul]

theorem part_spread {X : A → M3} (h : IsGlue u v X) (c : F9) (x : A) : part u v c (spread X) x = E9.symm (X x) c := by
  unfold part spread
  have h1 : ∀ y, wave c (-y) * ∑ d, E9.symm (X (x + tr u v y)) d = ∑ d, wave (d - c) y * E9.symm (X x) d := fun y => by
    rw [mul_sum]; exact sum_congr rfl fun d _ => by rw [glue_tr h, ← wave_sub]; ring
  simp only [h1]
  rw [sum_comm]
  simp only [← sum_mul, wave_sum, sub_eq_zero, ite_mul, zero_mul]
  rw [sum_ite_eq' univ c, if_pos (mem_univ c)]; ring

/-- **Every `SU(3)` field with flux is folded light.** -/
theorem fold_spread {X : A → M3} (h : IsGlue u v X) : fold u v (spread X) = X := funext fun x => by
  have h1 : (fun c => part u v c (spread X) x) = E9.symm (X x) := funext fun c => part_spread h c x
  unfold fold; rw [h1, LinearEquiv.apply_symm_apply]

/-! ## Steps, levels and sizes -/

/-- **The fold commutes with every step of the lattice.** -/
theorem fold_step (f : A → ℂ) (a : A) : fold u v (fun x => f (x + a)) = fun x => fold u v f (x + a) := by
  funext x
  unfold fold
  congr 1; funext c
  unfold part
  congr 1
  exact sum_congr rfl fun y _ => by rw [add_right_comm]

theorem fold_add (f g : A → ℂ) : fold u v (fun x => f x + g x) = fun x => fold u v f x + fold u v g x := by
  funext x
  unfold fold
  rw [← map_add]; congr 1; funext c
  show part u v c _ x = part u v c f x + part u v c g x
  unfold part; rw [← mul_add, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun y _ => by ring

theorem fold_smul (z : ℂ) (f : A → ℂ) : fold u v (fun x => z * f x) = fun x => z • fold u v f x := by
  funext x
  unfold fold
  rw [← map_smul]; congr 1; funext c
  show part u v c _ x = z * part u v c f x
  unfold part; rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by ring

theorem fold_zero : fold u v (fun _ : A => (0 : ℂ)) = fun _ => 0 := by
  have h := fold_smul (u := u) (v := v) 0 fun _ : A => (0 : ℂ)
  simpa using h

/-- The energy of a field of numbers for the moves `e`: twice the field less its two neighbours, for each move. -/
def lap {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V] (e : ι → A) (f : A → V) (x : A) : V := ∑ i, ((2 : ℂ) • f x + (-1 : ℂ) • (f (x + e i) + f (x + -e i)))

theorem fold_sum {ι : Type*} (s : Finset ι) (f : ι → A → ℂ) : fold u v (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, fold u v (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fold_zero (u := u) (v := v)
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := funext fun x => sum_insert hi
    rw [h1, fold_add, ih]
    funext x; rw [sum_insert hi]

/-- **The fold carries the energy of the light to the energy of the matrix field.** -/
theorem fold_lap {ι : Type*} [Fintype ι] (e : ι → A) (f : A → ℂ) : fold u v (lap e f) = lap e (fold u v f) := by
  unfold lap
  rw [fold_sum]
  funext x
  refine sum_congr rfl fun i _ => ?_
  have h1 : (fun x => (2 : ℂ) • f x + (-1 : ℂ) • (f (x + e i) + f (x + -e i))) = fun x => 2 * f x + -1 * (f (x + e i) + f (x + -e i)) := rfl
  rw [h1, fold_add (fun x => 2 * f x) fun x => -1 * (f (x + e i) + f (x + -e i)), fold_smul, fold_smul, fold_add (fun x => f (x + e i)) fun x => f (x + -e i), fold_step, fold_step]

theorem trace_gl (c : F9) : Matrix.trace (gl c) = if c = 0 then 3 else 0 := by
  have h := gl_orth 0 c
  rw [gl_zero, conjTranspose_one, Matrix.one_mul] at h
  rw [h]; by_cases h0 : c = 0
  · rw [if_pos h0, if_pos h0.symm]
  · rw [if_neg h0, if_neg (Ne.symm h0)]

/-- **The fold is a field of gluons, with no part without colour, exactly if the light adds to nothing over the nine places.** -/
theorem colourless_iff (f : A → ℂ) (x : A) : Matrix.trace (fold u v f x) = 0 ↔ ∑ y, f (x + tr u v y) = 0 := by
  have h1 : Matrix.trace (fold u v f x) = 1 / 3 * ∑ y, f (x + tr u v y) := by
    unfold fold
    rw [E9_apply, trace_sum]
    simp only [trace_smul, trace_gl, smul_eq_mul, mul_ite, mul_zero]
    rw [sum_ite_eq' univ (0 : F9), if_pos (mem_univ _)]
    unfold part
    have : ∀ y, wave 0 (-y) = 1 := fun y => by rw [wave_apply]; simp [wedge]
    simp only [this, one_mul]; ring
  rw [h1]
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (by norm_num), fun h => by rw [h, mul_zero]⟩

/-- **The levels of the gluons are those of light on the box three times as wide**, the light that adds to nothing over the nine places. Any moves `e`, any level `E`. -/
theorem folded_light {ι : Type*} [Fintype ι] (e : ι → A) (E : ℂ) :
    (∃ X : A → M3, IsGlue u v X ∧ (∀ x, Matrix.trace (X x) = 0) ∧ X ≠ 0 ∧ lap e X = fun x => E • X x) ↔
      ∃ f : A → ℂ, IsLight u v f ∧ (∀ x, ∑ y, f (x + tr u v y) = 0) ∧ f ≠ 0 ∧ lap e f = fun x => E * f x := by
  constructor
  · rintro ⟨X, hX, ht, h0, hE⟩
    have hf := fold_spread hX
    refine ⟨spread X, spread_light hX, fun x => (colourless_iff _ x).1 (by rw [hf]; exact ht x), fun h => h0 ?_, ?_⟩
    · rw [← hf, h]; exact fold_zero
    · have h1 : fold u v (lap e (spread X)) = fold u v (fun x => E * spread X x) := by rw [fold_lap, hf, hE, fold_smul, hf]
      have h2 := congrArg spread h1
      rwa [spread_fold, spread_fold] at h2
  · rintro ⟨f, hf, ht, h0, hE⟩
    refine ⟨fold u v f, fold_glue hf, fun x => (colourless_iff f x).2 (ht x), fun h => h0 ?_, by rw [← fold_lap, hE, fold_smul]⟩
    have h1 := congrArg spread h
    rw [spread_fold] at h1
    rw [h1]; funext x
    show ∑ c, E9.symm (0 : M3) c = 0
    rw [map_zero]; simp

/-- **The size of the matrix is a third of that of the light over the nine places.** -/
theorem fold_size {f : A → ℂ} (h : IsLight u v f) (x : A) : Matrix.trace ((fold u v f x)ᴴ * fold u v f x) = 1 / 3 * ∑ y, conj (f (x + tr u v y)) * f (x + tr u v y) := by
  unfold fold
  rw [E9_size]
  have h1 : ∀ y, f (x + tr u v y) = ∑ c, wave c y * part u v c f x := fun y => by rw [← sum_part (u := u) (v := v) f]; exact sum_congr rfl fun c _ => part_tr h c y x
  have h2 : ∀ y, conj (f (x + tr u v y)) * f (x + tr u v y) = ∑ c, ∑ d, wave (d - c) y * (conj (part u v c f x) * part u v d f x) := fun y => by
    rw [h1, map_sum, sum_mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [map_mul, ← wave_neg, ← wave_sub]; ring
  simp only [h2]
  rw [sum_comm]
  have h3 : ∀ c, ∑ y, ∑ d, wave (d - c) y * (conj (part u v c f x) * part u v d f x) = 9 * (conj (part u v c f x) * part u v c f x) := fun c => by
    rw [sum_comm]
    simp only [← sum_mul, wave_sum, sub_eq_zero, ite_mul, zero_mul]
    rw [sum_ite_eq' univ c, if_pos (mem_univ c)]
  simp only [h3]
  rw [← mul_sum]; ring

/-! ## Products -/

variable (u v)

/-- The product of folded light: each two parts with the third of a turn that they pick up. -/
def star (f g : A → ℂ) (x : A) : ℂ := ∑ c, ∑ d, ph c d * (part u v c f x * part u v d g x)

variable {u v}

/-- The product of light is the same sum without the phase. -/
theorem plain_mul (f g : A → ℂ) (x : A) : f x * g x = ∑ c, ∑ d, part u v c f x * part u v d g x := by
  rw [← sum_mul_sum, sum_part, sum_part]

theorem glue_mul {X Y : A → M3} (hX : IsGlue u v X) (hY : IsGlue u v Y) : IsGlue u v fun x => X x * Y x := by
  have h : ∀ {W P Q : M3}, Wᴴ * W = 1 → W * P * Wᴴ * (W * Q * Wᴴ) = W * (P * Q) * Wᴴ := fun {W P Q} hW => by
    calc W * P * Wᴴ * (W * Q * Wᴴ) = W * P * (Wᴴ * W) * Q * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨fun x => ?_, fun x => ?_⟩
  · show X (x + u) * Y (x + u) = clock * (X x * Y x) * clockᴴ
    rw [hX.1, hY.1]; exact h (star_Wm 0)
  · show X (x + v) * Y (x + v) = shift * (X x * Y x) * shiftᴴ
    rw [hX.2, hY.2]; exact h (star_Wm 2)

theorem E9_single (c : F9) (z : ℂ) : E9 (Pi.single c z) = z • gl c := by
  rw [E9_apply, sum_eq_single c (fun d _ hd => by rw [Pi.single_eq_of_ne hd, zero_smul]) fun h => absurd (mem_univ c) h, Pi.single_eq_same]

/-- **The product of two gluon fields is the fold of the light's product with a third of a turn in it.** -/
theorem fold_mul {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) : (fun x => fold u v f x * fold u v g x) = fold u v (star u v f g) := by
  have h1 : spread (fun x => fold u v f x * fold u v g x) = star u v f g := funext fun x => by
    have h2 : fold u v f x * fold u v g x = E9 (∑ c, ∑ d, Pi.single (c + d) (ph c d * (part u v c f x * part u v d g x))) := by
      unfold fold
      rw [E9_apply, E9_apply, sum_mul_sum, map_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [map_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [E9_single, Matrix.smul_mul, Matrix.mul_smul, gl_mul, smul_smul, smul_smul]; congr 1; ring
    unfold spread star
    simp only [h2, LinearEquiv.symm_apply_apply, Finset.sum_apply]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    simp
  rw [← h1, fold_spread (glue_mul (fold_glue hf) (fold_glue hg))]

end RH.FoldedLight
