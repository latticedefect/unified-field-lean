import Vendor.Whole.Jan01.CrystalStep.Periods
import Vendor.Whole.Dec24.ColourLattice.Centre

/-!
# The colour flux of `SU(3)` on the four forward moves of the crystal

The crystal is `ℤ⁴` with time along `(1,1,1,1)`: a link goes to the next layer, one for each of four moves, or back. With one point in each layer the field at one time is four matrices of `SU(3)`, and the flux
is carried by the links `C, C⁻¹, S, S⁻¹`, with `C` the clock and `S` the shift (`RH.ColourLattice.clockSU`, `shiftSU`).

* `W`: the four links. `plaq_one`: with the flux `zz` in the faces every face is at its minimum there.
* `gl c`: the gluon of colour `c ∈ F₉`, the matrix `C^a S^b`. **`link_gl`**: the link of the move `x` multiplies it by `ω^(x ∧ c)`.
* `avg X = ∑ W X W⁻¹`, what the four links do together. **`avg_gl`**: on the gluon `c` it is the sum of a wave over the nonzero squares of `F₉` (`avg_value`):
  `1` when the colour is a square, `−2` when it is not (`fast_slow`); four colours of each (`four_four`).
* **`avg_sq`**: on every matrix without trace, `avg² + avg = 2`. The golden ratio's `η² + η = 1` is the same equation with five in place of nine (`RH.CrystalStep.period_five`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open Finset Matrix StatementsV3 RH.ColourLattice RH.WallFlux RH.HeckeGauge

abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-- The cube root of unity. -/
abbrev om : ℂ := centreSU3

theorem om_cube : om ^ 3 = 1 := centre_pow_three

theorem om_prim : IsPrimitiveRoot om 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  push_cast at h
  exact h

theorem om_sum : 1 + om + om ^ 2 = 0 := by
  have h := om_prim.geom_sum_eq_zero (by norm_num)
  simpa [sum_range_succ] using h

theorem om_star : star om = om ^ 2 := by
  have h := centreSU3_mul_star
  have h3 := om_cube
  have h0 : om ≠ 0 := centreSU3_ne_zero
  have : om * star om = om * om ^ 2 := by rw [h]; rw [← h3]; ring
  exact mul_left_cancel₀ h0 this

/-! ## The links -/

/-- **The four links that carry the flux**: the clock, its inverse, the shift, its inverse. -/
def W : Fin 4 → SUN 3 := ![clockSU, clockSU⁻¹, shiftSU, shiftSU⁻¹]

/-- The flux in the face of two moves. -/
def zz (i j : Fin 4) : SUN 3 := W j * W i * (W j)⁻¹ * (W i)⁻¹

/-- The flux in every face is an element of the centre. -/
theorem zz_centre (i j : Fin 4) : ∃ k : ℕ, zz i j = RH.ColourGlue.centre 3 ^ k := by
  have h := clock_shift_centre
  have hc : ∀ g : SUN 3, RH.ColourGlue.centre 3 * g = g * RH.ColourGlue.centre 3 := fun g => by
    apply Subtype.ext
    show (RH.ColourGlue.root 3 • (1 : M3)) * (g : M3) = (g : M3) * (RH.ColourGlue.root 3 • (1 : M3))
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have h3 : RH.ColourGlue.centre 3 ^ 3 = 1 := RH.ColourGlue.centre_pow (N := 3)
  set z := RH.ColourGlue.centre 3 with hz
  have hinv : z⁻¹ = z ^ 2 := by
    rw [inv_eq_iff_mul_eq_one]; rw [← h3]; group
  have e1 : clockSU * shiftSU * clockSU⁻¹ * shiftSU⁻¹ = z := by rw [h]; group
  have e2 : shiftSU * clockSU * shiftSU⁻¹ * clockSU⁻¹ = z ^ 2 := by
    rw [← hinv, ← e1]; group
  have cz : ∀ g : SUN 3, g⁻¹ * z * g = z := fun g => by rw [mul_assoc, hc]; group
  have cz2 : ∀ g : SUN 3, g⁻¹ * z ^ 2 * g = z ^ 2 := fun g => by
    rw [mul_assoc, ((show Commute z g from hc g).pow_left 2).eq]; group
  have e3 : shiftSU * clockSU⁻¹ * shiftSU⁻¹ * clockSU = z := by
    have := cz clockSU; rw [← this]; nth_rewrite 1 [← e1]; group
  have e4 : clockSU⁻¹ * shiftSU * clockSU * shiftSU⁻¹ = z ^ 2 := by
    have := cz2 clockSU; rw [← this]; rw [← e2]; group
  have e5 : clockSU * shiftSU⁻¹ * clockSU⁻¹ * shiftSU = z ^ 2 := by
    have := cz2 shiftSU; rw [← this]; rw [← e2]; group
  have e6 : shiftSU⁻¹ * clockSU * shiftSU * clockSU⁻¹ = z := by
    have := cz shiftSU; rw [← this]; nth_rewrite 1 [← e1]; group
  have e7 : clockSU⁻¹ * shiftSU⁻¹ * clockSU * shiftSU = z := by
    have := cz (shiftSU * clockSU); rw [← this]; nth_rewrite 1 [← e1]; group
  have e8 : shiftSU⁻¹ * clockSU⁻¹ * shiftSU * clockSU = z ^ 2 := by
    have := cz2 (clockSU * shiftSU); rw [← this]; rw [← e2]; group
  have i1 : ∀ g : SUN 3, g⁻¹⁻¹ = g := inv_inv
  fin_cases i <;> fin_cases j <;> simp only [zz, W, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue, inv_inv]
  · exact ⟨0, by group⟩
  · exact ⟨0, by group⟩
  · exact ⟨2, e2⟩
  · exact ⟨1, by rw [pow_one]; exact e6⟩
  · exact ⟨0, by group⟩
  · exact ⟨0, by group⟩
  · exact ⟨1, by rw [pow_one]; exact e3⟩
  · exact ⟨2, e8⟩
  · exact ⟨1, by rw [pow_one]; exact e1⟩
  · exact ⟨2, e4⟩
  · exact ⟨0, by group⟩
  · exact ⟨0, by group⟩
  · exact ⟨2, e5⟩
  · exact ⟨1, by rw [pow_one]; exact e7⟩
  · exact ⟨0, by group⟩
  · exact ⟨0, by group⟩

/-- **With this flux every face closes**: the product round the face of the moves `i, j`, times its flux, is `1`. -/
theorem plaq_one (i j : Fin 4) : zz i j * (W i * W j * (W i)⁻¹ * (W j)⁻¹) = 1 := by unfold zz; group

/-! ## The gluons -/

/-- The wedge of two fluxes, `x ∧ c`. -/
def wedge (x c : F9) : ZMod 3 := x.re * c.im - x.im * c.re

/-- The wave `x ↦ ω^(x ∧ c)`. -/
def wave (c : F9) : AddChar F9 ℂ where
  toFun x := AddChar.zmodChar 3 om_cube (wedge x c)
  map_zero_eq_one' := by
    have : wedge 0 c = 0 := by simp [wedge]
    rw [this, AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    have : wedge (x + y) c = wedge x c + wedge y c := by simp only [wedge, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring
    rw [this, AddChar.map_add_eq_mul]

theorem wave_apply (c x : F9) : wave c x = om ^ (wedge x c).val := AddChar.zmodChar_apply om_cube _

theorem wedge_ne : ∀ a c : F9, a ≠ 0 → c ≠ 0 → ∃ y, wedge (a * y) c = 1 := by decide

theorem wave_primitive {c : F9} (hc : c ≠ 0) : (wave c).IsPrimitive := by
  intro a ha h
  obtain ⟨y, hy⟩ := wedge_ne a c ha hc
  have h1 := DFunLike.congr_fun h y
  rw [AddChar.mulShift_apply, AddChar.one_apply, wave_apply, hy] at h1
  have h2 : om ^ 1 = 1 := h1
  exact absurd ((centreSU3_pow_eq_one_iff 1).1 h2) (by norm_num)

/-- **What the four moves do to a gluon**: the sum of its wave over them solves `η² + η = 2`, so it is `1` or `−2`. -/
theorem avg_value {c : F9} (hc : c ≠ 0) :
    (∑ i, wave c (mv i)) ^ 2 + ∑ i, wave c (mv i) = 2 ∧ ((∑ i, wave c (mv i)) = 1 ∨ (∑ i, wave c (mv i)) = -2) := by
  rw [← period_moves]; exact period_nine (wave_primitive hc)

/-- **Fast and slow**: the sum is `1` when the colour is a square of `F₉`, and `−2` when it is not. -/
theorem fast_slow {c : F9} (hc : c ≠ 0) : ∑ i, wave c (mv i) = if IsSquare c then 1 else -2 := by
  have h := om_sum
  have key : ∀ c : F9, c ≠ 0 → (IsSquare c → ({wedge (mv 0) c, wedge (mv 1) c, wedge (mv 2) c, wedge (mv 3) c} : Multiset (ZMod 3)) = {0, 0, 1, 2}) ∧
      (¬ IsSquare c → ({wedge (mv 0) c, wedge (mv 1) c, wedge (mv 2) c, wedge (mv 3) c} : Multiset (ZMod 3)) = {1, 1, 2, 2}) := by decide
  have e : ∑ i, wave c (mv i) = (({wedge (mv 0) c, wedge (mv 1) c, wedge (mv 2) c, wedge (mv 3) c} : Multiset (ZMod 3)).map fun k => om ^ k.val).sum := by
    simp only [Fin.sum_univ_four, wave_apply, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
    ring
  have v0 : (0 : ZMod 3).val = 0 := rfl
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  split_ifs with hs
  · rw [e, (key c hc).1 hs]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton, v0, v1, v2]
    linear_combination h
  · rw [e, (key c hc).2 hs]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton, v1, v2]
    linear_combination 2 * h

/-- **Four gluons are fast and four are slow.** -/
theorem four_four : (univ.filter fun c : F9 => c ≠ 0 ∧ IsSquare c).card = 4 ∧ (univ.filter fun c : F9 => c ≠ 0 ∧ ¬ IsSquare c).card = 4 := by decide

/-! ## The same on matrices -/

/-- The gluon of colour `c`, the matrix `C^a S^b`. -/
def gl (c : F9) : M3 := clock ^ c.re.val * shift ^ c.im.val

/-- The matrix of a link. -/
def Wm (i : Fin 4) : M3 := (W i : M3)

theorem Wm_star (i : Fin 4) : Wm i * (Wm i)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (W i).2).1)

theorem star_Wm (i : Fin 4) : (Wm i)ᴴ * Wm i = 1 := (Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (W i).2).1)

theorem Wm_eq : Wm 0 = clock ∧ Wm 1 = clockᴴ ∧ Wm 2 = shift ∧ Wm 3 = shiftᴴ := ⟨rfl, rfl, rfl, rfl⟩

theorem clock_shift_pow (n : ℕ) : clock * shift ^ n = om ^ n • (shift ^ n * clock) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, clock_shift, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pow_succ]

theorem shift_clock_pow (n : ℕ) : shift * clock ^ n = om ^ (2 * n) • (clock ^ n * shift) := by
  have h : shift * clock = om ^ 2 • (clock * shift) := by
    rw [clock_shift, smul_smul, show om ^ 2 * centreSU3 = om ^ 3 by ring, om_cube, one_smul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
    congr 1; ring

/-- If a link multiplies `X` by `ω^n`, its inverse multiplies it by `ω^(2n)`. -/
theorem turn_back {A X : M3} {n : ℕ} (h1 : Aᴴ * A = 1) (h : A * X * Aᴴ = om ^ n • X) : Aᴴ * X * A = om ^ (2 * n) • X := by
  have h2 : X = om ^ n • (Aᴴ * X * A) := by
    calc X = (Aᴴ * A) * X * (Aᴴ * A) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
      _ = Aᴴ * (A * X * Aᴴ) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_smul, Matrix.smul_mul]
  have h3 : om ^ (2 * n) * om ^ n = 1 := by rw [← pow_add, show 2 * n + n = 3 * n by ring, pow_mul, om_cube, one_pow]
  conv_rhs => rw [h2]
  rw [smul_smul, h3, one_smul]

/-- **The link of the move `x` multiplies the gluon of colour `c` by `ω^(x ∧ c)`.** -/
theorem link_gl (i : Fin 4) (c : F9) : Wm i * gl c * (Wm i)ᴴ = wave c (mv i) • gl c := by
  have hp : ∀ a b : ℕ, a % 3 = b % 3 → om ^ a = om ^ b := fun a b h => by rw [pow_eq_pow_mod a om_cube, pow_eq_pow_mod b om_cube, h]
  have k0 : clock * gl c * clockᴴ = om ^ c.im.val • gl c := by
    have h : clock * clockᴴ = 1 := Wm_star 0
    unfold gl
    calc _ = clock ^ c.re.val * (clock * shift ^ c.im.val) * clockᴴ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ', ← pow_succ]
      _ = om ^ c.im.val • (clock ^ c.re.val * shift ^ c.im.val * (clock * clockᴴ)) := by rw [clock_shift_pow, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one]
  have k2 : shift * gl c * shiftᴴ = om ^ (2 * c.re.val) • gl c := by
    have h : shift * shiftᴴ = 1 := Wm_star 2
    unfold gl
    calc _ = (shift * clock ^ c.re.val) * shift ^ c.im.val * shiftᴴ := by rw [← Matrix.mul_assoc]
      _ = om ^ (2 * c.re.val) • (clock ^ c.re.val * (shift * shift ^ c.im.val) * shiftᴴ) := by rw [shift_clock_pow, Matrix.smul_mul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = om ^ (2 * c.re.val) • (clock ^ c.re.val * shift ^ c.im.val * (shift * shiftᴴ)) := by rw [← pow_succ', pow_succ]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one]
  have v0 : ∀ c : F9, c.im.val % 3 = (wedge (mv 0) c).val % 3 := by decide
  have v1 : ∀ c : F9, (2 * c.im.val) % 3 = (wedge (mv 1) c).val % 3 := by decide
  have v2 : ∀ c : F9, (2 * c.re.val) % 3 = (wedge (mv 2) c).val % 3 := by decide
  have v3 : ∀ c : F9, (2 * (2 * c.re.val)) % 3 = (wedge (mv 3) c).val % 3 := by decide
  fin_cases i
  · show clock * gl c * clockᴴ = wave c (mv 0) • gl c
    rw [k0, wave_apply, hp _ _ (v0 c)]
  · show clockᴴ * gl c * clockᴴᴴ = wave c (mv 1) • gl c
    rw [conjTranspose_conjTranspose, turn_back (A := clock) (star_Wm 0) k0, wave_apply, hp _ _ (v1 c)]
  · show shift * gl c * shiftᴴ = wave c (mv 2) • gl c
    rw [k2, wave_apply, hp _ _ (v2 c)]
  · show shiftᴴ * gl c * shiftᴴᴴ = wave c (mv 3) • gl c
    rw [conjTranspose_conjTranspose, turn_back (A := shift) (star_Wm 2) k2, wave_apply, hp _ _ (v3 c)]

/-- What the four links do together: `∑ W X W⁻¹`. -/
def avg (X : M3) : M3 := ∑ i, Wm i * X * (Wm i)ᴴ

/-- **On the gluon `c` the four links together are the sum of its wave over the squares of `F₉`**: `1` when `c` is a square, `−2` when it is not. -/
theorem avg_gl {c : F9} (hc : c ≠ 0) : avg (gl c) = (if IsSquare c then (1 : ℂ) else -2) • gl c := by
  unfold avg
  simp only [link_gl]
  rw [← Finset.sum_smul, fast_slow hc]

theorem shift_star : shiftᴴ = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shift, Matrix.conjTranspose_apply]

theorem clock_star : clockᴴ = !![1, 0, 0; 0, om ^ 2, 0; 0, 0, om] := by
  have h := om_star
  have h3 := om_cube
  have h1 : (starRingEnd ℂ) om = om ^ 2 := h
  have h2 : (om ^ 2) ^ 2 = om := by linear_combination om * h3
  ext i j; fin_cases i <;> fin_cases j <;> simp [clock, Matrix.conjTranspose_apply, h1, h2]

/-- The four links together, entry by entry. -/
theorem avg_entry (X : M3) (i j : Fin 3) :
    avg X i j = if i = j then X.trace + X i i else X i j + X (i + 1) (j + 1) + X (i + 2) (j + 2) - 2 * X i j := by
  have h3 := om_cube
  have hs := om_sum
  have e : avg X = clock * X * clockᴴ + clockᴴ * X * clock + shift * X * shiftᴴ + shiftᴴ * X * shift := by
    unfold avg; rw [Fin.sum_univ_four, Wm_eq.1, Wm_eq.2.1, Wm_eq.2.2.1, Wm_eq.2.2.2, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
  rw [e, clock_star, shift_star]
  have a1 : (1 : Fin 3) + 1 = 2 := rfl
  have a2 : (2 : Fin 3) + 1 = 0 := rfl
  have a3 : (1 : Fin 3) + 2 = 0 := rfl
  have a4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp [clock, shift, a1, a2, a3, a4]
  · ring
  · linear_combination X 0 1 * hs
  · linear_combination X 0 2 * hs
  · linear_combination X 1 0 * hs
  · linear_combination 2 * X 1 1 * h3
  · linear_combination X 1 2 * hs + X 1 2 * om * h3
  · linear_combination X 2 0 * hs
  · linear_combination X 2 1 * hs + X 2 1 * om * h3
  · linear_combination 2 * X 2 2 * h3

theorem avg_trace {X : M3} (h : X.trace = 0) : (avg X).trace = 0 := by
  have h' := h
  rw [Matrix.trace_fin_three] at h' ⊢
  simp only [avg_entry, if_true, h]
  linear_combination h'

/-- **On the gluons the four links together solve `avg² + avg = 2`.** -/
theorem avg_sq {X : M3} (h : X.trace = 0) : avg (avg X) + avg X = (2 : ℂ) • X := by
  have a1 : (1 : Fin 3) + 1 = 2 := rfl
  have a2 : (2 : Fin 3) + 1 = 0 := rfl
  have a3 : (1 : Fin 3) + 2 = 0 := rfl
  have a4 : (2 : Fin 3) + 2 = 1 := rfl
  ext i j
  rw [Matrix.add_apply, avg_entry, avg_trace h]
  fin_cases i <;> fin_cases j <;> simp [avg_entry, h, a1, a2, a3, a4] <;> ring

end RH.CrystalStep
