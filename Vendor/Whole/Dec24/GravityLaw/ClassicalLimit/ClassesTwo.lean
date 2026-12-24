import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.Classes

/-!
# The classes of order three, the parabolic classes and the reflections

* `cd_ell3`: the rotations of order three are one class; the domain is `|z| > 1`, `|z − 1| > 1`.
* `cd_par`: the parabolic elements are the classes of `z ↦ z + n + 1`, `n ≥ 0`; the domain is a strip of width one.
* `cd_ref`: the reflections are the two classes of the walls `x = 0` and `x = ½`; the domains are quarter planes.

On the proof path: the second rotation term, the cusp term and the two walls of the trace formula of the table.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real ENNReal
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound

/-- Conjugating twice. -/
theorem cov_of' {A g h B : G2} (h1 : (h * (g * A * g⁻¹) * h⁻¹).val = B.val ∨ (h * (g * A * g⁻¹) * h⁻¹).val = -B.val) :
    (wr (h * g))⁻¹ * wr B * ((wr (h * g))⁻¹)⁻¹ = wr A := by
  refine cov_of (p := pE2) (g := h * g) ?_
  have e : h * g * A * (h * g)⁻¹ = h * (g * A * g⁻¹) * h⁻¹ := by group
  rw [e]; exact h1

theorem abs_le_one_cases {c : ℤ} (h : |c| ≤ 1) : c = -1 ∨ c = 0 ∨ c = 1 := by
  rcases abs_le.1 h with ⟨h1, h2⟩; omega

theorem abs_le_one_of_sq {c : ℤ} (h : 3 * c ^ 2 ≤ 4) : |c| ≤ 1 := by
  by_contra hcon; push Not at hcon
  have : 4 ≤ c ^ 2 := by rw [← sq_abs]; nlinarith
  linarith

/-! ## Rotations of order three -/

/-- Trace `±1`, determinant `1`. -/
def pE3 : ℤ → ℤ → Prop := fun t d => t ^ 2 = 1 ∧ d = 1

/-- The representative. -/
def repE3 (_ : Unit) : Cls (mkInv pE3) := ⟨wr U0, U0, rfl, by
  constructor <;> simp [U0, Matrix.trace_fin_two, Matrix.det_fin_two], ne_one_of (by decide) (by decide)⟩

/-- `|z| > 1`, `|z − 1| > 1`. -/
def DT : Set ℍ := {z | 1 < z.re ^ 2 + z.im ^ 2 ∧ 1 < (z.re - 1) ^ 2 + z.im ^ 2}

theorem measurableSet_DT : MeasurableSet DT :=
  (measurableSet_lt measurable_const ((continuous_re.pow 2).add (continuous_im.pow 2)).measurable).inter
    (measurableSet_lt measurable_const (((continuous_re.sub continuous_const).pow 2).add (continuous_im.pow 2)).measurable)

/-- `(−1 1; −1 0)`, the square of `U0`. -/
def U2 : G2 := ⟨!![-1, 1; -1, 0], !![0, -1; 1, -1], by decide, by decide⟩

theorem U0_act (z : ℍ) : 0 < (z.re - 1) ^ 2 + z.im ^ 2 ∧
    (wr U0 • z).re ^ 2 + (wr U0 • z).im ^ 2 = ((z.re - 1) ^ 2 + z.im ^ 2)⁻¹ ∧
    ((wr U0 • z).re - 1) ^ 2 + (wr U0 • z).im ^ 2 = (z.re ^ 2 + z.im ^ 2) / ((z.re - 1) ^ 2 + z.im ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := coord_of U0 0 (-1) 1 (-1) rfl z
  have hN : 0 < (z.re - 1) ^ 2 + z.im ^ 2 := by have := z.im_pos; positivity
  have e : (((1 : ℤ) : ℝ) * z.re + ((-1 : ℤ) : ℝ)) ^ 2 + (((1 : ℤ) : ℝ) * z.im) ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by push_cast; ring
  rw [e] at h1 h2
  refine ⟨hN, ?_, ?_⟩ <;> rw [h1, h2] <;> push_cast <;> field_simp <;> ring

theorem U2_act (z : ℍ) : 0 < z.re ^ 2 + z.im ^ 2 ∧
    ((wr U2 • z).re - 1) ^ 2 + (wr U2 • z).im ^ 2 = (z.re ^ 2 + z.im ^ 2)⁻¹ ∧
    (wr U2 • z).re ^ 2 + (wr U2 • z).im ^ 2 = ((z.re - 1) ^ 2 + z.im ^ 2) / (z.re ^ 2 + z.im ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := coord_of U2 (-1) 1 (-1) 0 rfl z
  have hN : 0 < z.re ^ 2 + z.im ^ 2 := by have := z.im_pos; positivity
  have e : (((-1 : ℤ) : ℝ) * z.re + ((0 : ℤ) : ℝ)) ^ 2 + (((-1 : ℤ) : ℝ) * z.im) ^ 2 = z.re ^ 2 + z.im ^ 2 := by push_cast; ring
  rw [e] at h1 h2
  refine ⟨hN, ?_, ?_⟩ <;> rw [h1, h2] <;> push_cast <;> field_simp <;> ring

/-- **One class of rotations of order three.** -/
theorem cd_ell3 : ClassData repE3 fun _ => DT where
  meas _ := measurableSet_DT
  uniq _ _ _ _ := rfl
  cov := by
    rintro ⟨γ, A, rfl, ⟨ht, hd⟩, h1⟩
    obtain ⟨g, hg⟩ := reduce_small _ A le_rfl
    obtain ⟨t1, d1⟩ := conj_td g A
    rw [hd, Matrix.det_fin_two] at d1
    rw [ht, hd] at hg
    have ht' : A.val.trace = 1 ∨ A.val.trace = -1 := by
      have h9 : (A.val.trace - 1) * (A.val.trace + 1) = 0 := by linear_combination ht
      rcases mul_eq_zero.1 h9 with h | h
      · left; omega
      · right; omega
    rw [Matrix.trace_fin_two] at t1
    suffices h : ∃ h : G2, (h * (g * A * g⁻¹) * h⁻¹).val = U0.val ∨ (h * (g * A * g⁻¹) * h⁻¹).val = -U0.val by
      obtain ⟨h, hh⟩ := h
      exact ⟨(), (wr (h * g))⁻¹, Cls.ext (by rw [cls_smul_val]; exact cov_of' hh)⟩
    generalize g * A * g⁻¹ = B at *
    rcases hg with h0 | ⟨h2, h3⟩
    · exfalso
      rw [h0, mul_zero, sub_zero] at d1
      have h4 : B.val 0 0 = 1 ∨ B.val 0 0 = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ d1)
      rcases h4 with h4 | h4 <;> rw [h4] at d1 t1 <;> rcases ht' with h5 | h5 <;> omega
    · have h3' : 3 * (B.val 1 0) ^ 2 ≤ 3 := h3.trans (by norm_num)
      have hc := abs_le_one_cases (abs_le_one_of_sq (by linarith : 3 * (B.val 1 0) ^ 2 ≤ 4))
      have hc1 : B.val 1 0 = 1 ∨ B.val 1 0 = -1 := by
        rcases hc with h | h | h
        · right; exact h
        · exfalso; rw [h] at h2; rw [abs_zero] at h2; have h9 := abs_nonpos_iff.1 h2; rcases ht' with h5 | h5 <;> omega
        · left; exact h
      have ha : B.val 0 0 = 0 ∨ B.val 0 0 = A.val.trace := by
        have h6 : |B.val 1 0| = 1 := by rcases hc1 with h | h <;> rw [h] <;> rfl
        rw [h6] at h2
        rcases abs_le.1 h2 with ⟨h7, h8⟩
        rcases ht' with h5 | h5 <;> rw [h5] at h7 h8 ⊢ <;> omega
      rcases ha with ha | ha
      · rw [ha] at t1 d1
        rcases hc1 with hc1 | hc1 <;> rcases ht' with h5 | h5 <;> rw [hc1] at d1 <;> rw [h5] at t1
        · refine ⟨JZ, Or.inr ?_⟩
          rw [conj_JZ, ha, hc1, show B.val 0 1 = -1 by linarith, show B.val 1 1 = 1 by linarith]; decide
        · refine ⟨1, Or.inl ?_⟩
          rw [one_mul, inv_one, mul_one, val_eta B, ha, hc1, show B.val 0 1 = -1 by linarith, show B.val 1 1 = -1 by linarith]; rfl
        · refine ⟨1, Or.inr ?_⟩
          rw [one_mul, inv_one, mul_one, val_eta B, ha, hc1, show B.val 0 1 = 1 by linarith, show B.val 1 1 = 1 by linarith]; decide
        · refine ⟨JZ, Or.inl ?_⟩
          rw [conj_JZ, ha, hc1, show B.val 0 1 = 1 by linarith, show B.val 1 1 = -1 by linarith]; decide
      · have hdd : B.val 1 1 = 0 := by linarith
        rw [hdd, mul_zero, zero_sub] at d1
        rcases hc1 with hc1 | hc1 <;> rcases ht' with h5 | h5 <;> rw [hc1] at d1 <;> rw [h5] at ha
        · refine ⟨w0, Or.inr ?_⟩
          rw [conj_w0, ha, hc1, hdd, show B.val 0 1 = -1 by linarith]; decide
        · refine ⟨JZ * w0, Or.inl ?_⟩
          rw [show JZ * w0 * B * (JZ * w0)⁻¹ = JZ * (w0 * B * w0⁻¹) * JZ⁻¹ by group, conj_JZ, conj_w0, ha, hc1, hdd,
            show B.val 0 1 = -1 by linarith]; decide
        · refine ⟨JZ * w0, Or.inr ?_⟩
          rw [show JZ * w0 * B * (JZ * w0)⁻¹ = JZ * (w0 * B * w0⁻¹) * JZ⁻¹ by group, conj_JZ, conj_w0, ha, hc1, hdd,
            show B.val 0 1 = 1 by linarith]; decide
        · refine ⟨w0, Or.inl ?_⟩
          rw [conj_w0, ha, hc1, hdd, show B.val 0 1 = 1 by linarith]; decide
  dcov _ := by
    filter_upwards [ae_circle 0 1, ae_circle 1 1, ae_re_ne (1 / 2)] with z h1 h2 h3
    rw [sub_zero, one_pow] at h1; rw [one_pow] at h2
    obtain ⟨a0, a1, a2⟩ := U0_act z
    obtain ⟨b0, b1, b2⟩ := U2_act z
    by_cases h : 1 < z.re ^ 2 + z.im ^ 2 ∧ 1 < (z.re - 1) ^ 2 + z.im ^ 2
    · exact ⟨_, comm_cls (B := U0) rfl 1 (by left; simp), by rw [map_one, one_smul]; exact h⟩
    · rcases lt_or_gt_of_ne h3 with hx | hx
      · -- `|z| < |z − 1|`
        have hz1 : z.re ^ 2 + z.im ^ 2 < 1 := by
          by_contra hcon
          exact h ⟨lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm h1), by nlinarith [lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm h1)]⟩
        refine ⟨_, comm_cls (B := U0) rfl U2 (by left; decide), ?_, ?_⟩
        · rw [b2, one_lt_div b0]; nlinarith
        · rw [b1]; exact (one_lt_inv₀ b0).2 hz1
      · have hz1 : (z.re - 1) ^ 2 + z.im ^ 2 < 1 := by
          by_contra hcon
          exact h ⟨by nlinarith [lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm h2)], lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm h2)⟩
        refine ⟨_, comm_cls (B := U0) rfl U0 (by left; rfl), ?_, ?_⟩
        · rw [a1]; exact (one_lt_inv₀ a0).2 hz1
        · rw [a2, one_lt_div a0]; nlinarith
  disj _ g hg h1 z hz := by
    obtain ⟨A, rfl⟩ := wr_surj g
    have h2 := stab_rel (A := A) (B := U0) (C := U0) (congrArg Cls.val hg)
    have hdet := det_val A
    rw [val_eta A] at h2
    simp only [U0, Matrix.mul_fin_two, Matrix.neg_of, Matrix.neg_cons, Matrix.neg_empty] at h2
    simp at h2
    have h3 : A.val 0 1 = -A.val 1 0 ∧ A.val 1 1 = A.val 0 0 - A.val 1 0 := by
      rcases h2 with ⟨⟨h3, h4⟩, h5, h6⟩ | ⟨⟨h3, h4⟩, h5, h6⟩
      · exact ⟨h3, by omega⟩
      · exfalso
        have e1 : A.val 0 0 = 0 := by omega
        have e2 : A.val 0 1 = 0 := by omega
        rw [e1, e2] at hdet; simp at hdet
    obtain ⟨h4, h5⟩ := h3
    rw [h4, h5] at hdet
    set a := A.val 0 0
    set c := A.val 1 0
    have h6 : (2 * a - c) ^ 2 + 3 * c ^ 2 = 4 := by
      rcases hdet with h | h
      · nlinarith
      · nlinarith [sq_nonneg (2 * a - c), sq_nonneg c]
    have hc := abs_le_one_cases (abs_le_one_of_sq (by nlinarith [sq_nonneg (2 * a - c)] : 3 * c ^ 2 ≤ 4))
    have hcase : wr A = 1 ∨ wr A = wr U0 ∨ wr A = wr U2 := by
      rcases hc with hc | hc | hc
      · rw [hc] at h6 h4 h5
        have h7 : (a + 1) * a = 0 := by nlinarith
        rcases mul_eq_zero.1 h7 with h8 | h8
        · right; right; refine wr_of_val (Or.inl ?_)
          rw [val_eta A, show A.val 0 0 = -1 by omega, h4, show A.val 1 0 = -1 from hc, h5, show a = -1 by omega]; decide
        · right; left; refine wr_of_val (Or.inr ?_)
          rw [val_eta A, show A.val 0 0 = 0 from h8, h4, show A.val 1 0 = -1 from hc, h5, h8]; decide
      · rw [hc] at h6 h4 h5
        have h7 : (a - 1) * (a + 1) = 0 := by nlinarith
        left; rw [← map_one wr]
        rcases mul_eq_zero.1 h7 with h8 | h8
        · refine wr_of_val (Or.inl ?_)
          rw [val_eta A, show A.val 0 0 = 1 by omega, h4, show A.val 1 0 = 0 from hc, h5, show a = 1 by omega]; decide
        · refine wr_of_val (Or.inr ?_)
          rw [val_eta A, show A.val 0 0 = -1 by omega, h4, show A.val 1 0 = 0 from hc, h5, show a = -1 by omega]; decide
      · rw [hc] at h6 h4 h5
        have h7 : (a - 1) * a = 0 := by nlinarith
        rcases mul_eq_zero.1 h7 with h8 | h8
        · right; right; refine wr_of_val (Or.inr ?_)
          rw [val_eta A, show A.val 0 0 = 1 by omega, h4, show A.val 1 0 = 1 from hc, h5, show a = 1 by omega]; decide
        · right; left; refine wr_of_val (Or.inl ?_)
          rw [val_eta A, show A.val 0 0 = 0 from h8, h4, show A.val 1 0 = 1 from hc, h5, h8]; decide
    rcases hcase with e | e | e
    · exact absurd e h1
    · rw [e]; rintro ⟨h7, -⟩
      obtain ⟨a0, a1, -⟩ := U0_act z
      rw [a1] at h7
      linarith [inv_lt_one_of_one_lt₀ hz.2]
    · rw [e]; rintro ⟨-, h7⟩
      obtain ⟨b0, b1, -⟩ := U2_act z
      rw [b1] at h7
      linarith [inv_lt_one_of_one_lt₀ hz.1]

/-! ## Parabolic elements -/

/-- Trace `±2`, determinant `1`. -/
def pPar : ℤ → ℤ → Prop := fun t d => t ^ 2 = 4 ∧ d = 1

/-- The translations by `n + 1`. -/
def repPar (n : ℕ) : Cls (mkInv pPar) := ⟨wr (Tm (n + 1)), Tm (n + 1), rfl, by
  constructor <;> simp [Tm, Matrix.trace_fin_two, Matrix.det_fin_two], ne_one_of
    (fun h => by have := congrFun (congrFun h 0) 1; simp [Tm] at this; omega)
    (fun h => by have := congrFun (congrFun h 0) 0; simp [Tm] at this)⟩

/-- The strip `0 ≤ x < 1`. -/
def DP : Set ℍ := {z | 0 ≤ z.re ∧ z.re < 1}

theorem Tm_act (m : ℤ) (z : ℍ) : (wr (Tm m) • z).re = z.re + m ∧ (wr (Tm m) • z).im = z.im := by
  obtain ⟨-, h1, h2⟩ := coord_of (Tm m) 1 m 0 1 rfl z
  constructor
  · rw [h2]; push_cast; simp
  · rw [h1]; push_cast; simp

theorem par_rel {A : G2} {n m : ℤ} (hn : 0 < n) (hm : 0 < m) (h : wr A * wr (Tm n) * (wr A)⁻¹ = wr (Tm m)) :
    A.val 1 0 = 0 ∧ n = m ∧ A.val 0 0 = A.val 1 1 := by
  have h2 := stab_rel h
  have hdet := det_val A
  rw [val_eta A] at h2
  simp only [Tm, Matrix.mul_fin_two, Matrix.neg_of, Matrix.neg_cons, Matrix.neg_empty] at h2
  simp at h2
  rcases h2 with ⟨⟨h3, h4⟩, h6⟩ | ⟨⟨h3, h4⟩, h5, h6⟩
  · have hc : A.val 1 0 = 0 := by
      rcases h3 with h | h
      · omega
      · exact h
    rw [hc, mul_zero, sub_zero] at hdet
    have h8 : A.val 0 0 * n = m * A.val 1 1 := by linarith
    have hd1 : A.val 1 1 = 1 ∨ A.val 1 1 = -1 := by
      refine Int.isUnit_iff.1 (isUnit_of_dvd_one ?_)
      rcases hdet with h | h
      · exact ⟨A.val 0 0, by linarith⟩
      · exact ⟨-A.val 0 0, by linarith⟩
    rcases hd1 with e | e <;> rw [e] at hdet h8 ⊢ <;> rcases hdet with h | h
    · have : A.val 0 0 = 1 := by linarith
      rw [this] at h8 ⊢; exact ⟨hc, by linarith, rfl⟩
    · have : A.val 0 0 = -1 := by linarith
      rw [this] at h8; omega
    · have : A.val 0 0 = -1 := by linarith
      rw [this] at h8 ⊢; exact ⟨hc, by linarith, rfl⟩
    · have : A.val 0 0 = 1 := by linarith
      rw [this] at h8; omega
  · exfalso
    have hc : A.val 1 0 = 0 := by omega
    rw [hc] at h3 h6 hdet
    have ha : A.val 0 0 = 0 := by linarith
    rw [ha] at hdet; simp at hdet

/-- **The parabolic classes.** -/
theorem cd_par : ClassData repPar fun _ => DP where
  meas _ := (measurableSet_le measurable_const continuous_re.measurable).inter (measurableSet_lt continuous_re.measurable measurable_const)
  uniq n m g h := by
    obtain ⟨A, rfl⟩ := wr_surj g
    have := (par_rel (by omega) (by omega) (congrArg Cls.val h)).2.1
    omega
  cov := by
    rintro ⟨γ, A, rfl, ⟨ht, hd⟩, h1⟩
    obtain ⟨g, hg⟩ := reduce_small _ A le_rfl
    obtain ⟨t1, d1⟩ := conj_td g A
    rw [hd, Matrix.det_fin_two] at d1
    rw [ht, hd] at hg
    rw [Matrix.trace_fin_two] at t1
    have hne : wr (g * A * g⁻¹) ≠ 1 := fun h => h1 (by
      rw [map_mul, map_mul, map_inv] at h
      have e : wr A = (wr g)⁻¹ * (wr g * wr A * (wr g)⁻¹) * wr g := by group
      rw [e, h]; group)
    suffices h : ∃ (h : G2) (n : ℕ), (h * (g * A * g⁻¹) * h⁻¹).val = (Tm (n + 1)).val ∨ (h * (g * A * g⁻¹) * h⁻¹).val = -(Tm (n + 1)).val by
      obtain ⟨h, n, hh⟩ := h
      exact ⟨n, (wr (h * g))⁻¹, Cls.ext (by rw [cls_smul_val]; exact cov_of' hh)⟩
    generalize g * A * g⁻¹ = B at *
    have hc : B.val 1 0 = 0 := by
      rcases hg with h | ⟨-, h⟩
      · exact h
      · have h' : 3 * (B.val 1 0) ^ 2 ≤ 0 := h.trans (by norm_num)
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    rw [hc, mul_zero, sub_zero] at d1
    have ha : B.val 0 0 = 1 ∧ B.val 1 1 = 1 ∨ B.val 0 0 = -1 ∧ B.val 1 1 = -1 := by
      rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ d1) with h | h <;> rw [h] at d1 ⊢
      · left; omega
      · right; omega
    have hb : B.val 0 1 ≠ 0 := fun h => hne (by
      rw [← map_one wr]
      refine wr_of_val ?_
      rw [val_eta B, hc, h]
      rcases ha with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
      · left; decide
      · right; decide)
    have key : ∀ b : ℤ, 0 < b → ((b.toNat - 1 : ℕ) : ℤ) + 1 = b := fun b hb => by omega
    rcases ha with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases lt_or_gt_of_ne hb with hs | hs
    · refine ⟨JZ, (-B.val 0 1).toNat - 1, Or.inl ?_⟩
      rw [conj_JZ, e1, e2, hc, neg_zero, key _ (by omega)]; rfl
    · refine ⟨1, (B.val 0 1).toNat - 1, Or.inl ?_⟩
      rw [one_mul, inv_one, mul_one, key _ hs]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, e1, e2, hc]
    · refine ⟨1, (-B.val 0 1).toNat - 1, Or.inr ?_⟩
      rw [one_mul, inv_one, mul_one, key _ (by omega)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, e1, e2, hc]
    · refine ⟨JZ, (B.val 0 1).toNat - 1, Or.inr ?_⟩
      rw [conj_JZ, e1, e2, hc, key _ hs]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Tm]
  dcov n := by
    refine ae_of_all _ fun z => ⟨_, comm_cls (B := Tm (n + 1)) rfl (Tm (-⌊z.re⌋)) (Or.inl ?_), ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    · obtain ⟨h1, -⟩ := Tm_act (-⌊z.re⌋) z
      show 0 ≤ (wr (Tm (-⌊z.re⌋)) • z).re ∧ (wr (Tm (-⌊z.re⌋)) • z).re < 1
      rw [h1]
      push_cast
      constructor <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]
  disj n g hg h1 z hz := by
    obtain ⟨A, rfl⟩ := wr_surj g
    obtain ⟨hc, -, had⟩ := par_rel (by omega) (by omega) (congrArg Cls.val hg)
    have hdet := det_val A
    rw [hc, mul_zero, sub_zero, had] at hdet
    have hd1 : A.val 1 1 = 1 ∨ A.val 1 1 = -1 := by
      rcases hdet with h | h
      · exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h)
      · nlinarith [mul_self_nonneg (A.val 1 1)]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, wr A = wr (Tm m) := by
      rcases hd1 with e | e
      · refine ⟨A.val 0 1, wr_of_val (Or.inl ?_)⟩
        rw [val_eta A, had, e, hc]; rfl
      · refine ⟨-A.val 0 1, wr_of_val (Or.inr ?_)⟩
        rw [val_eta A, had, e, hc]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Tm]
    have hm0 : m ≠ 0 := fun h => h1 (by
      rw [hm, h, ← map_one wr]; refine wr_of_val (Or.inl ?_); ext i j; fin_cases i <;> fin_cases j <;> simp [Tm])
    rw [hm]
    rintro ⟨h2, h3⟩
    rw [(Tm_act m z).1] at h2 h3
    obtain ⟨h4, h5⟩ := hz
    have h6 : (-1 : ℝ) < m := by linarith
    have h7 : (m : ℝ) < 1 := by linarith
    have h8 : -1 < m := by exact_mod_cast h6
    have h9 : m < 1 := by exact_mod_cast h7
    omega

/-! ## Reflections -/

/-- Trace `0`, determinant `−1`. -/
def pRef : ℤ → ℤ → Prop := fun t d => t = 0 ∧ d = -1

/-- The two walls. -/
def repRef : Bool → Cls (mkInv pRef)
  | false => ⟨wr JZ, JZ, rfl, by constructor <;> simp [JZ, Matrix.trace_fin_two, Matrix.det_fin_two], ne_one_of (by decide) (by decide)⟩
  | true => ⟨wr J1, J1, rfl, by constructor <;> simp [J1, Matrix.trace_fin_two, Matrix.det_fin_two], ne_one_of (by decide) (by decide)⟩

/-- `x > ½`, `|2z − 1| > 1`. -/
def DH : Set ℍ := {z | 0 < 2 * z.re - 1 ∧ 1 < (2 * z.re - 1) ^ 2 + (2 * z.im) ^ 2}

/-- `(1 −1; 2 −1)`. -/
def K2 : G2 := ⟨!![1, -1; 2, -1], !![-1, 1; -2, 1], by decide, by decide⟩

theorem half_act (z : ℍ) : 0 < (2 * z.re - 1) ^ 2 + (2 * z.im) ^ 2 ∧
    (2 * (wr J1 • z).re - 1 = -(2 * z.re - 1) ∧ (wr J1 • z).im = z.im) ∧
    (2 * (wr K1 • z).re - 1 = (2 * z.re - 1) / ((2 * z.re - 1) ^ 2 + (2 * z.im) ^ 2) ∧
      (wr K1 • z).im = z.im / ((2 * z.re - 1) ^ 2 + (2 * z.im) ^ 2)) ∧
    (2 * (wr K2 • z).re - 1 = -(2 * z.re - 1) / ((2 * z.re - 1) ^ 2 + (2 * z.im) ^ 2) ∧
      (wr K2 • z).im = z.im / ((2 * z.re - 1) ^ 2 + (2 * z.im) ^ 2)) := by
  have hN : 0 < (2 * z.re - 1) ^ 2 + (2 * z.im) ^ 2 := by have := z.im_pos; positivity
  obtain ⟨-, j1, j2⟩ := coord_of J1 (-1) 1 0 1 rfl z
  obtain ⟨-, k1, k2⟩ := coord_of K1 1 0 2 (-1) rfl z
  obtain ⟨-, l1, l2⟩ := coord_of K2 1 (-1) 2 (-1) rfl z
  have e : (((2 : ℤ) : ℝ) * z.re + ((-1 : ℤ) : ℝ)) ^ 2 + (((2 : ℤ) : ℝ) * z.im) ^ 2 = (2 * z.re - 1) ^ 2 + (2 * z.im) ^ 2 := by push_cast; ring
  rw [e] at k1 k2 l1 l2
  refine ⟨hN, ⟨?_, ?_⟩, ⟨?_, k1⟩, ⟨?_, l1⟩⟩
  · rw [j2]; push_cast; simp; ring
  · rw [j1]; push_cast; simp
  · rw [k2]; push_cast; field_simp; ring
  · rw [l2]; push_cast; field_simp; ring

theorem half_inv {x y : ℝ} (hN : 0 < x ^ 2 + (2 * y) ^ 2) :
    (x / (x ^ 2 + (2 * y) ^ 2)) ^ 2 + (2 * (y / (x ^ 2 + (2 * y) ^ 2))) ^ 2 = (x ^ 2 + (2 * y) ^ 2)⁻¹ := by
  field_simp

/-- **The two classes of reflections.** -/
theorem cd_ref : ClassData repRef fun i => cond i DH DQ where
  meas i := by
    cases i
    · exact measurableSet_DQ
    · exact (measurableSet_lt measurable_const ((continuous_const.mul continuous_re).sub continuous_const).measurable).inter
        (measurableSet_lt measurable_const ((((continuous_const.mul continuous_re).sub continuous_const).pow 2).add
          ((continuous_const.mul continuous_im).pow 2)).measurable)
  uniq i j g h := by
    obtain ⟨A, rfl⟩ := wr_surj g
    have hdet := det_val A
    have key : ∀ A : G2, ¬(A.val * JZ.val = J1.val * A.val ∨ A.val * JZ.val = -(J1.val * A.val)) := fun A h2 => by
      have hdet := det_val A
      rw [val_eta A] at h2
      simp only [JZ, J1, Matrix.mul_fin_two, Matrix.neg_of, Matrix.neg_cons, Matrix.neg_empty] at h2
      simp at h2
      rcases h2 with h2 | h2
      · have e1 : A.val 1 0 = 0 := by omega
        have e2 : A.val 1 1 = 2 * A.val 0 1 := by omega
        rw [e1, e2] at hdet
        have h9 : 2 * (A.val 0 0 * A.val 0 1) = 1 ∨ 2 * (A.val 0 0 * A.val 0 1) = -1 := by
          rcases hdet with h | h
          · left; linarith
          · right; linarith
        omega
      · have e1 : A.val 1 1 = 0 := by omega
        have e2 : A.val 1 0 = 2 * A.val 0 0 := by omega
        rw [e1, e2] at hdet
        have h9 : 2 * (A.val 0 1 * A.val 0 0) = 1 ∨ 2 * (A.val 0 1 * A.val 0 0) = -1 := by
          rcases hdet with h | h
          · right; linarith
          · left; linarith
        omega
    cases i <;> cases j
    · rfl
    · exact absurd (stab_rel (congrArg Cls.val h)) (key A)
    · exfalso
      refine key A⁻¹ (stab_rel (A := A⁻¹) (B := JZ) (C := J1) ?_)
      have h2 : wr A * wr J1 * (wr A)⁻¹ = wr JZ := congrArg Cls.val h
      rw [map_inv, ← h2]; group
    · rfl
  cov := by
    rintro ⟨γ, A, rfl, ⟨ht, hd⟩, h1⟩
    obtain ⟨g, hg⟩ := reduce_small _ A le_rfl
    obtain ⟨t1, d1⟩ := conj_td g A
    rw [hd, Matrix.det_fin_two] at d1
    rw [ht, hd] at hg
    rw [ht, Matrix.trace_fin_two] at t1
    suffices h : ∃ (h : G2), ((h * (g * A * g⁻¹) * h⁻¹).val = JZ.val ∨ (h * (g * A * g⁻¹) * h⁻¹).val = -JZ.val) ∨
        ((h * (g * A * g⁻¹) * h⁻¹).val = J1.val ∨ (h * (g * A * g⁻¹) * h⁻¹).val = -J1.val) by
      obtain ⟨h, hh | hh⟩ := h
      · exact ⟨false, (wr (h * g))⁻¹, Cls.ext (by rw [cls_smul_val]; exact cov_of' hh)⟩
      · exact ⟨true, (wr (h * g))⁻¹, Cls.ext (by rw [cls_smul_val]; exact cov_of' hh)⟩
    generalize g * A * g⁻¹ = B at *
    have hdd : B.val 1 1 = -B.val 0 0 := by linarith
    by_cases hc : B.val 1 0 = 0
    · rw [hc, mul_zero, sub_zero, hdd] at d1
      have ha : B.val 0 0 = 1 ∨ B.val 0 0 = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (B.val 0 0) (by linarith))
      rcases ha with ha | ha
      · refine ⟨Tm ((B.val 0 1 + 1) / 2), ?_⟩
        rw [conj_Tm, hdd, hc, ha]
        rcases Int.emod_two_eq_zero_or_one (B.val 0 1) with h | h
        · left; right
          rw [show B.val 0 1 + (B.val 0 1 + 1) / 2 * -1 - (B.val 0 1 + 1) / 2 * (1 + (B.val 0 1 + 1) / 2 * 0) = 0 by omega]; simp; decide
        · right; right
          rw [show B.val 0 1 + (B.val 0 1 + 1) / 2 * -1 - (B.val 0 1 + 1) / 2 * (1 + (B.val 0 1 + 1) / 2 * 0) = -1 by omega]; simp; decide
      · refine ⟨Tm (-(B.val 0 1 / 2)), ?_⟩
        rw [conj_Tm, hdd, hc, ha]
        rcases Int.emod_two_eq_zero_or_one (B.val 0 1) with h | h
        · left; left
          rw [show B.val 0 1 + -(B.val 0 1 / 2) * - -1 - -(B.val 0 1 / 2) * (-1 + -(B.val 0 1 / 2) * 0) = 0 by omega]; simp; decide
        · right; left
          rw [show B.val 0 1 + -(B.val 0 1 / 2) * - -1 - -(B.val 0 1 / 2) * (-1 + -(B.val 0 1 / 2) * 0) = 1 by omega]; simp; decide
    · obtain ⟨h2, h3⟩ := hg.resolve_left hc
      have h3' : 3 * (B.val 1 0) ^ 2 ≤ 4 := h3.trans (by norm_num)
      have hc1 := abs_le_one_cases (abs_le_one_of_sq h3')
      have hc2 : |B.val 1 0| = 1 := by rcases hc1 with h | h | h; · rw [h]; rfl
                                       · exact absurd h hc
                                       · rw [h]; rfl
      rw [sub_zero, hc2, abs_mul, show |(2 : ℤ)| = 2 by rfl] at h2
      have ha : B.val 0 0 = 0 := by have := abs_nonneg (B.val 0 0); exact abs_eq_zero.1 (by omega)
      refine ⟨L1, Or.inr ?_⟩
      have e : (L1⁻¹).val = !![1, 0; -1, 1] := rfl
      rw [ha, neg_zero] at hdd
      rw [ha, zero_mul, zero_sub] at d1
      rw [Units.val_mul, Units.val_mul, e, val_eta B, ha, hdd]
      rcases hc1 with h | h | h
      · right; rw [h] at d1 ⊢; rw [show B.val 0 1 = -1 by linarith]; decide
      · exact absurd h hc
      · left; rw [h] at d1 ⊢; rw [show B.val 0 1 = 1 by linarith]; decide
  dcov i := by
    cases i
    · filter_upwards [quarter_cov] with z hz
      rcases hz with h | h | h | h
      · exact ⟨_, comm_cls (B := JZ) rfl 1 (by left; simp), h⟩
      · exact ⟨_, comm_cls (B := JZ) rfl JZ (by left; rfl), h⟩
      · exact ⟨_, comm_cls (B := JZ) rfl S0 (by right; decide), h⟩
      · exact ⟨_, comm_cls (B := JZ) rfl w0 (by right; decide), h⟩
    · filter_upwards [ae_re_ne (1 / 2), ae_circle (1 / 2) (1 / 2)] with z h1 h2
      obtain ⟨hN, ⟨j1, j2⟩, ⟨k1, k2⟩, l1, l2⟩ := half_act z
      have h1' : 2 * z.re - 1 ≠ 0 := fun h => h1 (by linarith)
      have h2' : (2 * z.re - 1) ^ 2 + (2 * z.im) ^ 2 ≠ 1 := fun h => h2 (by nlinarith)
      have hin := half_inv hN
      rcases lt_or_gt_of_ne h1' with hx | hx <;> rcases lt_or_gt_of_ne h2' with hr | hr
      · refine ⟨_, comm_cls (B := J1) rfl K2 (by right; decide), ?_, ?_⟩
        · rw [l1]; exact div_pos (by linarith) hN
        · rw [l1, l2, neg_div, neg_sq, hin]; exact (one_lt_inv₀ hN).2 hr
      · exact ⟨_, comm_cls (B := J1) rfl J1 (by left; rfl), by rw [j1]; linarith, by rw [j1, j2, neg_sq]; exact hr⟩
      · refine ⟨_, comm_cls (B := J1) rfl K1 (by right; decide), ?_, ?_⟩
        · rw [k1]; exact div_pos hx hN
        · rw [k1, k2, hin]; exact (one_lt_inv₀ hN).2 hr
      · exact ⟨_, comm_cls (B := J1) rfl 1 (by left; simp), by rw [map_one, one_smul]; exact ⟨hx, hr⟩⟩
  disj i g hg h1 z hz := by
    obtain ⟨A, rfl⟩ := wr_surj g
    have hdet := det_val A
    cases i
    · have h2 := stab_rel (A := A) (B := JZ) (C := JZ) (congrArg Cls.val hg)
      refine quarter ?_ h1 hz
      rw [val_eta A] at h2
      simp only [JZ, Matrix.mul_fin_two, Matrix.neg_of, Matrix.neg_cons, Matrix.neg_empty] at h2
      simp at h2
      omega
    · have h2 := stab_rel (A := A) (B := J1) (C := J1) (congrArg Cls.val hg)
      rw [val_eta A] at h2
      simp only [J1, Matrix.mul_fin_two, Matrix.neg_of, Matrix.neg_cons, Matrix.neg_empty] at h2
      simp at h2
      have hcase : wr A = 1 ∨ wr A = wr J1 ∨ wr A = wr K1 ∨ wr A = wr K2 := by
        rcases h2 with h2 | h2
        · have e1 : A.val 1 0 = 0 := by omega
          have e2 : A.val 1 1 = A.val 0 0 + 2 * A.val 0 1 := by omega
          rw [e1, mul_zero, sub_zero] at hdet
          have hd1 : A.val 0 0 = 1 ∨ A.val 0 0 = -1 := by
            refine Int.isUnit_iff.1 (isUnit_of_dvd_one ?_)
            rcases hdet with h | h
            · exact ⟨A.val 1 1, by linarith⟩
            · exact ⟨-A.val 1 1, by linarith⟩
          rcases hd1 with e | e <;> rcases hdet with h | h <;> rw [e] at h e2
          · left; rw [← map_one wr]; refine wr_of_val (Or.inl ?_)
            rw [val_eta A, e, e1, show A.val 1 1 = 1 by omega, show A.val 0 1 = 0 by omega]; decide
          · right; left; refine wr_of_val (Or.inr ?_)
            rw [val_eta A, e, e1, show A.val 1 1 = -1 by omega, show A.val 0 1 = -1 by omega]; decide
          · left; rw [← map_one wr]; refine wr_of_val (Or.inr ?_)
            rw [val_eta A, e, e1, show A.val 1 1 = -1 by omega, show A.val 0 1 = 0 by omega]; decide
          · right; left; refine wr_of_val (Or.inl ?_)
            rw [val_eta A, e, e1, show A.val 1 1 = 1 by omega, show A.val 0 1 = 1 by omega]; decide
        · have e1 : A.val 1 0 = 2 * A.val 0 0 := by omega
          have e2 : A.val 1 1 = -A.val 0 0 := by omega
          rw [e1, e2] at hdet
          have hd1 : A.val 0 0 = 1 ∨ A.val 0 0 = -1 := by
            refine Int.isUnit_iff.1 (isUnit_of_dvd_one ?_)
            rcases hdet with h | h
            · exact ⟨-A.val 0 0 - 2 * A.val 0 1, by linarith⟩
            · exact ⟨A.val 0 0 + 2 * A.val 0 1, by linarith⟩
          rcases hd1 with e | e <;> rcases hdet with h | h <;> rw [e] at h e1 e2
          · right; right; right; refine wr_of_val (Or.inl ?_)
            rw [val_eta A, e, e1, e2, show A.val 0 1 = -1 by omega]; decide
          · right; right; left; refine wr_of_val (Or.inl ?_)
            rw [val_eta A, e, e1, e2, show A.val 0 1 = 0 by omega]; decide
          · right; right; right; refine wr_of_val (Or.inr ?_)
            rw [val_eta A, e, e1, e2, show A.val 0 1 = 1 by omega]; decide
          · right; right; left; refine wr_of_val (Or.inr ?_)
            rw [val_eta A, e, e1, e2, show A.val 0 1 = 0 by omega]; decide
      obtain ⟨hN, ⟨j1, j2⟩, ⟨k1, k2⟩, l1, l2⟩ := half_act z
      obtain ⟨hz1, hz2⟩ := hz
      have hin := half_inv hN
      have hlt := inv_lt_one_of_one_lt₀ hz2
      rcases hcase with e | e | e | e
      · exact absurd e h1
      · rw [e]; rintro ⟨h7, -⟩; rw [j1] at h7; linarith
      · rw [e]; rintro ⟨-, h7⟩; rw [k1, k2, hin] at h7; linarith
      · rw [e]; rintro ⟨h7, -⟩; rw [l1, neg_div] at h7; have := div_pos hz1 hN; linarith

end RH.GravityLaw.ClassicalLimit
