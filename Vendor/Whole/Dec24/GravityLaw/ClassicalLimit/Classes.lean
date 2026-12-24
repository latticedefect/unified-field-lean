import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Unfold

/-!
# The conjugacy classes of the reflection group that are not hyperbolic

`wr A` is the element of the reflection group `W` of an integer matrix `A` of determinant `±1`; `wr A = wr B` exactly when
`A = ± B`.

* `reduce_small`: every matrix is conjugate to one with lower left entry `0`, or with `3c² ≤ |t² − 4 det|`.
* `cd_ell2`, `cd_ell3`, `cd_par`, `cd_ref`: the classes of order two rotations (one), of order three rotations (one), of parabolic
  elements (one for each `n ≥ 1`) and of reflections (two, the walls `x = 0` and `x = ½`), with domains of the centralisers.

On the proof path: these are the elliptic, cusp and boundary terms of the trace formula of the table.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real ENNReal
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound

/-- Integer matrices of determinant `±1`. -/
abbrev G2 := GL (Fin 2) ℤ

/-- The element of the reflection group. -/
def wr : G2 →* W := rho.rangeRestrict

theorem wr_val (A : G2) : ((wr A : W) : Equiv.Perm ℍ) = rho A := rfl

theorem wr_surj (g : W) : ∃ A, wr A = g := by
  obtain ⟨A, hA⟩ := g.2
  exact ⟨A, Subtype.ext hA⟩

theorem wr_neg (A : G2) : wr (-A) = wr A := Subtype.ext (rho_neg A)

theorem wr_eq {A B : G2} (h : wr A = wr B) : A = B ∨ A = -B := by
  have h1 : rho (B⁻¹ * A) = 1 := by
    have := congrArg Subtype.val h
    rw [wr_val, wr_val] at this
    rw [map_mul, map_inv, this, inv_mul_cancel]
  rcases rho_eq_one h1 with e | e
  · left; rw [← mul_one B, ← e, mul_inv_cancel_left]
  · right; rw [← mul_inv_cancel_left B A, e, mul_neg, mul_one]

theorem chi_wr (A : G2) : chi (wr A) = (A.val.det : ℤ) := chi_eq rfl

/-- `|c z + d|²`. -/
def Nq (A : G2) (z : ℍ) : ℝ := ((A.val 1 0 : ℝ) * z.re + A.val 1 1) ^ 2 + ((A.val 1 0 : ℝ) * z.im) ^ 2

theorem det_val (A : G2) : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 ∨
    A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = -1 := by
  have := det_cases A
  rwa [Matrix.det_fin_two] at this

theorem sl_coord (σ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    let N := ((σ.1 1 0 : ℝ) * z.re + σ.1 1 1) ^ 2 + ((σ.1 1 0 : ℝ) * z.im) ^ 2
    0 < N ∧ (σ • z).im = z.im / N ∧
      (σ • z).re = (((σ.1 0 0 : ℝ) * z.re + σ.1 0 1) * ((σ.1 1 0 : ℝ) * z.re + σ.1 1 1) + (σ.1 0 0 : ℝ) * σ.1 1 0 * z.im ^ 2) / N := by
  intro N
  have hd : (denom σ z : ℂ) = ((σ.1 1 0 : ℤ) : ℂ) * z + ((σ.1 1 1 : ℤ) : ℂ) := by rw [ModularGroup.denom_apply]
  have hn : Complex.normSq (denom σ z) = N := by
    rw [hd, Complex.normSq_apply]; simp [N]; ring
  have hN : 0 < N := by rw [← hn]; exact Complex.normSq_pos.2 (denom_ne_zero _ z)
  refine ⟨hN, by rw [ModularGroup.im_smul_eq_div_normSq, hn], ?_⟩
  have h1 : ((σ • z : ℍ) : ℂ) = (((σ.1 0 0 : ℤ) : ℂ) * z + ((σ.1 0 1 : ℤ) : ℂ)) / (((σ.1 1 0 : ℤ) : ℂ) * z + ((σ.1 1 1 : ℤ) : ℂ)) := by
    exact coe_specialLinearGroup_apply σ z
  rw [← coe_re, h1, ← hd, Complex.div_re, hn, hd]
  simp
  ring

/-- **The action in coordinates**, the same for both signs of the determinant. -/
theorem wr_coord (A : G2) (z : ℍ) : 0 < Nq A z ∧ (wr A • z).im = z.im / Nq A z ∧
    (wr A • z).re = (((A.val 0 0 : ℝ) * z.re + A.val 0 1) * ((A.val 1 0 : ℝ) * z.re + A.val 1 1) +
      (A.val 0 0 : ℝ) * A.val 1 0 * z.im ^ 2) / Nq A z := by
  rcases det_cases A with h | h
  · have e : wr A • z = toSL A h • z := rho_of_det_one h z
    rw [e]; exact sl_coord (toSL A h) z
  · have e : wr A • z = J • (toSL (JZ * A) (det_JZ_mul' h) • z) := rho_of_det_neg h z
    obtain ⟨h1, h2, h3⟩ := sl_coord (toSL (JZ * A) (det_JZ_mul' h)) z
    have e1 : ∀ j, (toSL (JZ * A) (det_JZ_mul' h)).1 1 j = A.val 1 j := fun j => by
      show (JZ * A).val 1 j = _
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [JZ]
    have e0 : ∀ j, (toSL (JZ * A) (det_JZ_mul' h)).1 0 j = -A.val 0 j := fun j => by
      show (JZ * A).val 0 j = _
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [JZ]
    simp only [e1, e0] at h1 h2 h3
    refine ⟨h1, by rw [e, J_im, h2]; rfl, ?_⟩
    rw [e, J_re, h3, ← neg_div]
    congr 1; push_cast; ring

/-- The action of an explicit matrix. -/
theorem coord_of (A : G2) (a b c d : ℤ) (h : A.val = !![a, b; c, d]) (z : ℍ) :
    0 < ((c : ℝ) * z.re + d) ^ 2 + ((c : ℝ) * z.im) ^ 2 ∧
    (wr A • z).im = z.im / (((c : ℝ) * z.re + d) ^ 2 + ((c : ℝ) * z.im) ^ 2) ∧
    (wr A • z).re = (((a : ℝ) * z.re + b) * ((c : ℝ) * z.re + d) + (a : ℝ) * c * z.im ^ 2) /
      (((c : ℝ) * z.re + d) ^ 2 + ((c : ℝ) * z.im) ^ 2) := by
  have h1 := wr_coord A z
  rw [Nq, h] at h1
  exact h1

/-! ## Reduction -/

/-- The matrix of a translation. -/
def Tm (n : ℤ) : G2 := ⟨!![1, n; 0, 1], !![1, -n; 0, 1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
  by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- The matrix `(0 1; 1 0)`. -/
def w0 : G2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

theorem conj_Tm (n : ℤ) (A : G2) : (Tm n * A * (Tm n)⁻¹).val =
    !![A.val 0 0 + n * A.val 1 0, A.val 0 1 + n * A.val 1 1 - n * (A.val 0 0 + n * A.val 1 0); A.val 1 0, A.val 1 1 - n * A.val 1 0] := by
  have e : ((Tm n)⁻¹).val = !![1, -n; 0, 1] := rfl
  rw [Units.val_mul, Units.val_mul, e, Matrix.eta_fin_two A.val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Tm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem conj_w0 (A : G2) : (w0 * A * w0⁻¹).val = !![A.val 1 1, A.val 1 0; A.val 0 1, A.val 0 0] := by
  have e : (w0⁻¹).val = !![0, 1; 1, 0] := rfl
  rw [Units.val_mul, Units.val_mul, e, Matrix.eta_fin_two A.val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w0, Matrix.mul_apply, Fin.sum_univ_two]

theorem conj_JZ (A : G2) : (JZ * A * JZ⁻¹).val = !![A.val 0 0, -A.val 0 1; -A.val 1 0, A.val 1 1] := by
  have e : (JZ⁻¹).val = !![-1, 0; 0, 1] := rfl
  rw [Units.val_mul, Units.val_mul, e, Matrix.eta_fin_two A.val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem conj_td (g A : G2) : (g * A * g⁻¹).val.trace = A.val.trace ∧ (g * A * g⁻¹).val.det = A.val.det := by
  constructor
  · rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  · have h : (g.val * (g⁻¹).val).det = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
    rw [Matrix.det_mul] at h
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
    linear_combination A.val.det * h

/-- **Reduction** by translations and `(0 1; 1 0)`. -/
theorem reduce_small (n : ℕ) : ∀ A : G2, (A.val 1 0).natAbs ≤ n → ∃ g : G2,
    (g * A * g⁻¹).val 1 0 = 0 ∨ (|2 * (g * A * g⁻¹).val 0 0 - A.val.trace| ≤ |(g * A * g⁻¹).val 1 0| ∧
      3 * ((g * A * g⁻¹).val 1 0) ^ 2 ≤ |A.val.trace ^ 2 - 4 * A.val.det|) := by
  induction n with
  | zero => intro A h; exact ⟨1, Or.inl (by simpa using h)⟩
  | succ n ih =>
    intro A h
    by_cases hc : A.val 1 0 = 0
    · exact ⟨1, Or.inl (by simpa using hc)⟩
    set a := A.val 0 0
    set c := A.val 1 0
    set t := A.val.trace with ht
    -- the translation
    obtain ⟨m, hm⟩ : ∃ m : ℤ, |2 * (a + m * c) - t| ≤ |c| := by
      refine ⟨-(((2 * a - t) + |c|) / (2 * |c|)) * c.sign, ?_⟩
      have hc0 : 0 < |c| := abs_pos.2 hc
      have h1 := Int.mul_ediv_add_emod ((2 * a - t) + |c|) (2 * |c|)
      have h2 := Int.emod_nonneg ((2 * a - t) + |c|) (by omega : 2 * |c| ≠ 0)
      have h3 := Int.emod_lt_of_pos ((2 * a - t) + |c|) (by omega : 0 < 2 * |c|)
      have h4 : c.sign * c = |c| := Int.sign_mul_self_eq_abs c
      have h5 : 2 * (a + -(((2 * a - t) + |c|) / (2 * |c|)) * c.sign * c) - t =
          2 * a - t - 2 * |c| * (((2 * a - t) + |c|) / (2 * |c|)) := by rw [mul_assoc, h4]; ring
      rw [h5, abs_le]
      constructor <;> linarith
    set B := Tm m * A * (Tm m)⁻¹ with hB
    have hBv := conj_Tm m A
    have hB10 : B.val 1 0 = c := by rw [hB, hBv]; rfl
    have hB00 : B.val 0 0 = a + m * c := by rw [hB, hBv]; rfl
    obtain ⟨hBt, hBd⟩ := conj_td (Tm m) A
    rw [← hB] at hBt hBd
    have hrel : 4 * (B.val 0 1 * c) = t ^ 2 - 4 * A.val.det - (2 * (a + m * c) - t) ^ 2 := by
      have h1 := hBd; have h2 := hBt
      rw [Matrix.det_fin_two, hB00, hB10] at h1
      rw [Matrix.trace_fin_two, hB00] at h2
      rw [← h1, ht, ← h2]; ring
    by_cases hb : (B.val 0 1).natAbs ≤ n
    · obtain ⟨g, hg⟩ := ih (w0 * B * w0⁻¹) (by rw [conj_w0]; exact hb)
      obtain ⟨h1, h2⟩ := conj_td w0 B
      rw [h1, h2, hBt, hBd] at hg
      refine ⟨g * w0 * Tm m, ?_⟩
      have e : g * w0 * Tm m * A * (g * w0 * Tm m)⁻¹ = g * (w0 * B * w0⁻¹) * g⁻¹ := by rw [hB]; group
      rw [e]; exact hg
    · refine ⟨Tm m, Or.inr ⟨by rw [← hB, hB00, hB10]; exact hm, ?_⟩⟩
      rw [← hB, hB10]
      have h1 : |c| ≤ |B.val 0 1| := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; omega
      have h2 : 4 * c ^ 2 ≤ |4 * (B.val 0 1 * c)| := by
        rw [abs_mul, abs_mul, ← sq_abs c, show |(4 : ℤ)| = 4 by rfl]
        nlinarith [abs_nonneg c]
      have h3 : (2 * (a + m * c) - t) ^ 2 ≤ c ^ 2 := sq_le_sq.2 hm
      rw [hrel] at h2
      have h4 := abs_sub (t ^ 2 - 4 * A.val.det) ((2 * (a + m * c) - t) ^ 2)
      have h5 : |(2 * (a + m * c) - t) ^ 2| = (2 * (a + m * c) - t) ^ 2 := abs_of_nonneg (sq_nonneg _)
      linarith

/-! ## Sets of classes given by trace and determinant -/

/-- The set of classes of the matrices with a property stable under `±` and conjugation. -/
def mkInv (p : ℤ → ℤ → Prop) : InvSet where
  car := {γ | ∃ A : G2, wr A = γ ∧ p A.val.trace A.val.det ∧ γ ≠ 1}
  inv := fun g γ ⟨A, hA, hp, h1⟩ => by
    obtain ⟨B, rfl⟩ := wr_surj g
    obtain ⟨h2, h3⟩ := conj_td B A
    refine ⟨B * A * B⁻¹, by rw [map_mul, map_mul, map_inv, hA], by rw [h2, h3]; exact hp, fun h => h1 ?_⟩
    have : γ = (wr B)⁻¹ * (wr B * γ * (wr B)⁻¹) * wr B := by group
    rw [this, h]; group

/-- A stabiliser relation in matrices. -/
theorem stab_rel {A B C : G2} (h : wr A * wr B * (wr A)⁻¹ = wr C) :
    A.val * B.val = C.val * A.val ∨ A.val * B.val = -(C.val * A.val) := by
  have h1 : wr (A * B) = wr (C * A) := by rw [map_mul, map_mul, ← h]; group
  rcases wr_eq h1 with e | e
  · left; rw [← Units.val_mul, e, Units.val_mul]
  · right; rw [← Units.val_mul, e, Units.val_neg, Units.val_mul]

theorem wr_of_val {A B : G2} (h : A.val = B.val ∨ A.val = -B.val) : wr A = wr B := by
  rcases h with h | h
  · rw [Units.ext h]
  · rw [show A = -B from Units.ext (by rw [Units.val_neg]; exact h), wr_neg]

theorem val_eta (A : G2) : A.val = !![A.val 0 0, A.val 0 1; A.val 1 0, A.val 1 1] := Matrix.eta_fin_two _

/-! ## Null sets -/

theorem ae_re_ne (c : ℝ) : ∀ᵐ z : ℍ, z.re ≠ c := by
  rw [ae_iff]
  refine volume_zero_of_image (measure_mono_null ?_ (volume_line c))
  rintro _ ⟨z, hz, rfl⟩
  simpa using hz

theorem ae_circle (a r : ℝ) : ∀ᵐ z : ℍ, (z.re - a) ^ 2 + z.im ^ 2 ≠ r ^ 2 := by
  rw [ae_iff]
  refine volume_zero_of_image (measure_mono_null ?_ (Measure.addHaar_sphere volume ((a : ℝ) : ℂ) |r|))
  rintro _ ⟨z, hz, rfl⟩
  simp only [ne_eq, not_not, mem_ofPred_eq] at hz
  rw [mem_sphere_iff_norm, ← abs_of_nonneg (norm_nonneg _), ← sq_eq_sq_iff_abs_eq_abs, Complex.sq_norm, Complex.normSq_apply]
  simp
  linarith

/-! ## The explicit elements -/

/-- `S = (0 −1; 1 0)`. -/
def S0 : G2 := ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by decide, by decide⟩
/-- `(0 −1; 1 −1)`, of order three in `W`. -/
def U0 : G2 := ⟨!![0, -1; 1, -1], !![-1, 1; -1, 0], by decide, by decide⟩
/-- `(−1 1; 0 1)`, the reflection in `x = ½`. -/
def J1 : G2 := ⟨!![-1, 1; 0, 1], !![-1, 1; 0, 1], by decide, by decide⟩
/-- `(1 0; 1 1)`. -/
def L1 : G2 := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by decide, by decide⟩
/-- `(1 0; 2 −1)`. -/
def K1 : G2 := ⟨!![1, 0; 2, -1], !![1, 0; 2, -1], by decide, by decide⟩

theorem ne_one_of {A : G2} (h : A.val ≠ 1) (h' : A.val ≠ -1) : wr A ≠ 1 := fun e => by
  rcases wr_eq (B := 1) (by rw [e, map_one]) with e | e
  · exact h (by rw [e]; rfl)
  · exact h' (by rw [e]; rfl)

/-- An element of the set, conjugated. -/
theorem cov_of {p : ℤ → ℤ → Prop} {A g : G2} {B : G2} (h1 : (g * A * g⁻¹).val = B.val ∨ (g * A * g⁻¹).val = -B.val) :
    (wr g)⁻¹ * wr B * ((wr g)⁻¹)⁻¹ = wr A := by
  have h2 := wr_of_val h1
  rw [map_mul, map_mul, map_inv] at h2
  rw [← h2]; group

/-! ## Rotations of order two -/

/-- Trace `0`, determinant `1`. -/
def pE2 : ℤ → ℤ → Prop := fun t d => t = 0 ∧ d = 1

/-- The representative. -/
def repE2 (_ : Unit) : Cls (mkInv pE2) := ⟨wr S0, S0, rfl, by
  constructor <;> simp [S0, Matrix.trace_fin_two, Matrix.det_fin_two], ne_one_of (by decide) (by decide)⟩

/-- The quarter plane `x > 0`, `|z| > 1`. -/
def DQ : Set ℍ := {z | 0 < z.re ∧ 1 < z.re ^ 2 + z.im ^ 2}

theorem measurableSet_DQ : MeasurableSet DQ :=
  (measurableSet_lt measurable_const continuous_re.measurable).inter
    (measurableSet_lt measurable_const ((continuous_re.pow 2).add (continuous_im.pow 2)).measurable)

/-- The four maps of the quarter plane. -/
theorem quarter {A : G2} (h : (A.val 1 0 = 0 ∧ A.val 0 1 = 0) ∨ (A.val 0 0 = 0 ∧ A.val 1 1 = 0)) (h1 : wr A ≠ 1) {z : ℍ} (hz : z ∈ DQ) :
    wr A • z ∉ DQ := by
  obtain ⟨hN, him, hre⟩ := wr_coord A z
  have hy := z.im_pos
  rintro ⟨h2, h3⟩
  obtain ⟨h4, h5⟩ := hz
  have hdet := det_val A
  rcases h with ⟨hc, hb⟩ | ⟨ha, hd⟩
  · -- the diagonal ones: `±1` and `±J`
    rw [hc, hb, mul_zero, sub_zero] at hdet
    have hd1 : A.val 1 1 = 1 ∨ A.val 1 1 = -1 := by
      refine Int.isUnit_iff.1 (isUnit_of_dvd_one ?_)
      rcases hdet with h | h
      · exact ⟨A.val 0 0, by linarith⟩
      · exact ⟨-A.val 0 0, by linarith⟩
    have hneg : A.val 0 0 * A.val 1 1 = -1 := by
      refine hdet.resolve_left fun h => h1 ?_
      rw [← map_one wr]
      refine wr_of_val ?_
      rw [val_eta A, hc, hb]
      rcases hd1 with e | e <;> rw [e] at h ⊢
      · left; rw [show A.val 0 0 = 1 by linarith]; decide
      · right; rw [show A.val 0 0 = -1 by linarith]; decide
    rw [hre, hc, hb] at h2
    have h6 : 0 < ((A.val 0 0 : ℝ) * z.re) * (A.val 1 1 : ℝ) := by
      have := (div_pos_iff_of_pos_right hN).1 h2
      simpa using this
    have h7 : (A.val 0 0 : ℝ) * A.val 1 1 = -1 := by exact_mod_cast hneg
    nlinarith
  · rw [hre, him, ha, hd] at h3
    simp only [Int.cast_zero, zero_mul, zero_add, add_zero] at h3
    have hcb : (A.val 0 1 * A.val 1 0) ^ 2 = 1 := by
      rw [ha, zero_mul, zero_sub] at hdet
      rcases hdet with h | h <;> nlinarith
    have hNq : Nq A z = (A.val 1 0 : ℝ) ^ 2 * (z.re ^ 2 + z.im ^ 2) := by rw [Nq, hd]; push_cast; ring
    have hc2 : (A.val 1 0) ^ 2 = 1 ∧ (A.val 0 1) ^ 2 = 1 := by
      have h8 : A.val 1 0 ≠ 0 := fun h => by rw [h] at hcb; simp at hcb
      have h9 : A.val 0 1 ≠ 0 := fun h => by rw [h] at hcb; simp at hcb
      have h10 := sq_pos_of_ne_zero h8
      have h11 := sq_pos_of_ne_zero h9
      have h12 : (A.val 0 1) ^ 2 * (A.val 1 0) ^ 2 = 1 := by rw [← hcb]; ring
      constructor <;> nlinarith
    have hc2R : (A.val 1 0 : ℝ) ^ 2 = 1 := by exact_mod_cast hc2.1
    have hb2R : (A.val 0 1 : ℝ) ^ 2 = 1 := by exact_mod_cast hc2.2
    rw [hNq, hc2R, one_mul] at h3
    have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
    have e : ((A.val 0 1 : ℝ) * ((A.val 1 0 : ℝ) * z.re) / (z.re ^ 2 + z.im ^ 2)) ^ 2 + (z.im / (z.re ^ 2 + z.im ^ 2)) ^ 2 =
        (z.re ^ 2 + z.im ^ 2)⁻¹ := by
      rw [div_pow, div_pow, mul_pow, mul_pow, hc2R, hb2R]; field_simp
    rw [e] at h3
    have := inv_lt_one_of_one_lt₀ h5
    linarith

/-- Some of the four maps takes almost every point into the quarter plane. -/
theorem quarter_cov : ∀ᵐ z : ℍ, wr 1 • z ∈ DQ ∨ wr JZ • z ∈ DQ ∨ wr S0 • z ∈ DQ ∨ wr w0 • z ∈ DQ := by
  filter_upwards [ae_re_ne 0, ae_circle 0 1] with z h1 h2
  rw [sub_zero, one_pow] at h2
  have hy := z.im_pos
  have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  obtain ⟨-, j1, j2⟩ := coord_of JZ (-1) 0 0 1 rfl z
  obtain ⟨-, s1, s2⟩ := coord_of S0 0 (-1) 1 0 rfl z
  obtain ⟨-, w1, w2⟩ := coord_of w0 0 1 1 0 rfl z
  norm_num at j1 j2 s1 s2 w1 w2
  have hin : (z.re / (z.re ^ 2 + z.im ^ 2)) ^ 2 + (z.im / (z.re ^ 2 + z.im ^ 2)) ^ 2 = (z.re ^ 2 + z.im ^ 2)⁻¹ := by
    rw [div_pow, div_pow]; field_simp
  simp only [DQ, mem_ofPred_eq, map_one, one_smul, j1, j2, s1, s2, w1, w2]
  rcases lt_or_gt_of_ne h1 with hx | hx <;> rcases lt_or_gt_of_ne h2 with hr | hr
  · right; right; left
    refine ⟨div_pos (by linarith) hpos, ?_⟩
    rw [neg_div, neg_sq, hin]; exact (one_lt_inv₀ hpos).2 hr
  · right; left; exact ⟨by linarith, by linarith [neg_sq z.re]⟩
  · right; right; right
    exact ⟨div_pos hx hpos, by rw [hin]; exact (one_lt_inv₀ hpos).2 hr⟩
  · left; exact ⟨hx, hr⟩

/-- From a covering by elements that commute with the representative. -/
theorem comm_cls {S : InvSet} {σ : Cls S} {B : G2} (hB : wr B = σ.val) (A : G2) (h : A.val * B.val = B.val * A.val ∨ A.val * B.val = -(B.val * A.val)) :
    wr A • σ = σ := by
  ext1
  rw [cls_smul_val, ← hB, ← map_mul, ← map_inv, ← map_mul]
  have h1 : wr (A * B) = wr (B * A) := wr_of_val (by rw [Units.val_mul, Units.val_mul]; exact h)
  rw [map_mul, h1, ← map_mul, mul_inv_cancel_right]

/-- **One class of rotations of order two**, with the quarter plane as domain. -/
theorem cd_ell2 : ClassData repE2 fun _ => DQ where
  meas _ := measurableSet_DQ
  uniq _ _ _ _ := rfl
  cov := by
    rintro ⟨γ, A, rfl, ⟨ht, hd⟩, h1⟩
    obtain ⟨g, hg⟩ := reduce_small _ A le_rfl
    refine ⟨(), (wr g)⁻¹, Cls.ext ?_⟩
    rw [cls_smul_val]
    refine cov_of (p := pE2) ?_
    obtain ⟨t1, d1⟩ := conj_td g A
    rw [ht, Matrix.trace_fin_two] at t1
    rw [hd, Matrix.det_fin_two] at d1
    rw [ht, hd] at hg
    set B := (g * A * g⁻¹).val
    have hη : B = !![B 0 0, B 0 1; B 1 0, B 1 1] := Matrix.eta_fin_two _
    rcases hg with h0 | ⟨h2, h3⟩
    · exfalso
      rw [h0, show B 1 1 = -B 0 0 by linarith] at d1; nlinarith [sq_nonneg (B 0 0)]
    · norm_num at h3
      have hc : |B 1 0| ≤ 1 := by
        by_contra hcon; push Not at hcon
        have : 4 ≤ (B 1 0) ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      rw [sub_zero] at h2
      have ha : B 0 0 = 0 := by rw [abs_mul, show |(2 : ℤ)| = 2 by rfl] at h2; have := abs_nonneg (B 0 0); exact abs_eq_zero.1 (by omega)
      have hdd : B 1 1 = 0 := by linarith
      rw [ha] at d1
      rcases (abs_le.1 hc) with ⟨h4, h5⟩
      rw [hη, ha, hdd]
      have : B 1 0 = -1 ∨ B 1 0 = 0 ∨ B 1 0 = 1 := by omega
      rcases this with e | e | e <;> rw [e] at d1 ⊢
      · right; rw [show B 0 1 = 1 by linarith]; decide
      · simp at d1
      · left; rw [show B 0 1 = -1 by linarith]; decide
  dcov _ := by
    filter_upwards [quarter_cov] with z hz
    rcases hz with h | h | h | h
    · exact ⟨_, comm_cls (B := S0) rfl 1 (by left; simp), h⟩
    · exact ⟨_, comm_cls (B := S0) rfl JZ (by right; decide), h⟩
    · exact ⟨_, comm_cls (B := S0) rfl S0 (by left; rfl), h⟩
    · exact ⟨_, comm_cls (B := S0) rfl w0 (by right; decide), h⟩
  disj _ g hg h1 z hz := by
    obtain ⟨A, rfl⟩ := wr_surj g
    have h2 := stab_rel (A := A) (B := S0) (C := S0) (congrArg Cls.val hg)
    refine quarter ?_ h1 hz
    have hdet := det_val A
    rw [val_eta A] at h2
    simp only [S0, Matrix.mul_fin_two, Matrix.neg_of, Matrix.neg_cons, Matrix.neg_empty] at h2
    simp at h2
    rcases h2 with ⟨⟨h3, h4⟩, h5, h6⟩ | ⟨⟨h3, h4⟩, h5, h6⟩
    · have h7 : A.val 1 0 * A.val 0 0 = 0 := by
        have h8 : (A.val 0 0) ^ 2 + (A.val 1 0) ^ 2 = 1 := by
          rcases hdet with h | h <;> rw [h3, h5] at h <;> nlinarith [sq_nonneg (A.val 0 0), sq_nonneg (A.val 1 0)]
        have h9 : (A.val 0 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (A.val 1 0)]
        have h10 : (A.val 1 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (A.val 0 0)]
        by_contra h11
        obtain ⟨h12, h13⟩ := mul_ne_zero_iff.1 h11
        have := sq_pos_of_ne_zero h12
        have := sq_pos_of_ne_zero h13
        omega
      rcases mul_eq_zero.1 h7 with h8 | h8
      · left; exact ⟨h8, by omega⟩
      · right; exact ⟨h8, by omega⟩
    · have h7 : A.val 1 0 * A.val 0 0 = 0 := by
        have h8 : (A.val 0 0) ^ 2 + (A.val 1 0) ^ 2 = 1 := by
          rcases hdet with h | h <;> rw [h3, h5] at h <;> nlinarith [sq_nonneg (A.val 0 0), sq_nonneg (A.val 1 0)]
        have h9 : (A.val 0 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (A.val 1 0)]
        have h10 : (A.val 1 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (A.val 0 0)]
        by_contra h11
        obtain ⟨h12, h13⟩ := mul_ne_zero_iff.1 h11
        have := sq_pos_of_ne_zero h12
        have := sq_pos_of_ne_zero h13
        omega
      rcases mul_eq_zero.1 h7 with h8 | h8
      · left; exact ⟨h8, by omega⟩
      · right; exact ⟨h8, by omega⟩

end RH.GravityLaw.ClassicalLimit
