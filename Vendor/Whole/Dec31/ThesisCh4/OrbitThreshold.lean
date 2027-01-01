import Mathlib
import Vendor.Nov01.BrandtCharpoly

/-!
# Thesis chapter 4 (September text), §4.5.2b: the orbit-b modes split 4 + 8 at the isogeny threshold `|λ| = q = 2`

Tom, 2026-12-31: "just stick with what I have, the eigenvalues and the logic, and see if you can apply them in lean".

Source: `thesis_final/04_substrate/chapter.md` as of commit `df9e46f0c` (25 September 2026), §4.5.2b, "The orbit-b 12 = 4 + 8
splits at the isogeny threshold |λ| = q = 2": the twelve orbit-b eigenvalues of `B₂(167)` split into `σ₁ = 4` with `|λ| > q`
and `rank E₈ = 8` with `|λ| < q`; **no eigenvalue sits on `|λ| = 2`**; the threshold is the isogeny degree `q = 2` that defines
the matrix, not a fitted boundary. The hexagonal time `t = iπ/6` draws the same line: `|1 − e^{−iπλ/6}| < 1` exactly when
`|λ| < 2` ("the resonance window IS the isogeny threshold"). The same placement gives the chapter's Krein signature `(8⁺, 7⁻)`
(§4.1.4c, §4.5.6): six orbit-b roots negative, six positive, with the photon `3` and the golden `1/φ` positive and `−φ` negative.

**What this file proves.**
* `orbitB_roots`: the thesis's orbit-b factor `Q_b` (the tree's `qbCoeffs`) has exactly twelve real roots, all simple, in the
  twelve intervals cut by `−3, −5/2, −2, −5/4, −1, −1/2, 0, 1, 79/50, 17/10, 2, 5/2, 3`; the first two and the last two have
  `|x| > 2`, the middle eight `|x| < 2`; the first six are negative and the last six positive. Every real root is one of them.
* `eigen_root`: every real eigenvalue `t` of `B₂(167)` has `(t − 3)(t² + t − 1)Q_b(t) = 0` (from the tree's kernel-checked
  `charpoly_factor_annihilates_vendored`).
* `no_eigenvalue_on_threshold`: **no real eigenvalue of `B₂(167)` has `|t| = 2`.**
* `eigenvalue_places`: every real eigenvalue of `B₂(167)` is `3`, a root of `T² + T − 1`, or one of the twelve placed roots.
* `resonance_window`: for `|λ| ≤ 6`, `2 − 2 cos(πλ/6) < 1 ↔ |λ| < 2`, and `normSq_one_sub_exp`: `|1 − e^{−iθ}|² = 2 − 2 cos θ`.

**Used by name.** `RH.Connect.BrandtCharpoly.charpoly_factor_annihilates_vendored`, `qbCoeffs`, `evalMat`, `brandt167`.

**What is not here.** That the characteristic polynomial of `B₂(167)` *equals* `(T − 3)(T² + T − 1)Q_b(T)` (Sage-checked, the
thesis's Appendix A.1) is not proved in Lean: the file shows where every eigenvalue can be, not the multiplicity of each place.
With that equality the twelve places are the twelve orbit-b eigenvalues, one each, and the counts `4 + 8` and `(8⁺, 7⁻)` are
counts of eigenvalues.

**Triviality check.** `orbitB_roots` is twelve intermediate-value arguments plus `card roots ≤ degree`; the content is the
placement, which is the chapter's claim. `no_eigenvalue_on_threshold` is the statement the chapter makes, on the tree's matrix.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh4

open Polynomial Matrix

/-- The thesis's orbit-b factor `Q_b`, degree 12, over `ℝ` (coefficients `RH.Connect.BrandtCharpoly.qbCoeffs`). -/
def qb : ℝ[X] :=
  X ^ 12 - 2 * X ^ 11 - 17 * X ^ 10 + 33 * X ^ 9 + 103 * X ^ 8 - 189 * X ^ 7 - 277 * X ^ 6 + 447 * X ^ 5
    + 363 * X ^ 4 - 433 * X ^ 3 - 205 * X ^ 2 + 120 * X + 9

theorem qb_eval (x : ℝ) : qb.eval x = x ^ 12 - 2 * x ^ 11 - 17 * x ^ 10 + 33 * x ^ 9 + 103 * x ^ 8 - 189 * x ^ 7
    - 277 * x ^ 6 + 447 * x ^ 5 + 363 * x ^ 4 - 433 * x ^ 3 - 205 * x ^ 2 + 120 * x + 9 := by
  simp [qb]

theorem qb_natDegree : qb.natDegree = 12 := by
  unfold qb
  compute_degree!

theorem qb_ne_zero : qb ≠ 0 := by
  intro h
  have h12 := qb_natDegree
  rw [h] at h12
  simp at h12

/-- A sign change of `Q_b` on `[a, b]` gives a root inside. -/
theorem root_between {a b : ℝ} (hab : a < b) (h : qb.eval a * qb.eval b < 0) :
    ∃ x ∈ Set.Ioo a b, qb.eval x = 0 := by
  have hc : ContinuousOn (fun x => qb.eval x) (Set.Icc a b) := qb.continuous.continuousOn
  rcases lt_or_ge (qb.eval a) 0 with ha | ha
  · have hb : 0 < qb.eval b := by
      by_contra hb
      push_neg at hb
      nlinarith [mul_nonneg_of_nonpos_of_nonpos ha.le hb]
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hab.le hc ⟨ha, hb⟩
    exact ⟨x, hx, hfx⟩
  · have hb : qb.eval b < 0 := by
      by_contra hb
      push_neg at hb
      nlinarith [mul_nonneg ha hb]
    have ha' : 0 < qb.eval a := by
      rcases ha.lt_or_eq with ha | ha
      · exact ha
      · rw [← ha] at h
        simp at h
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hab.le hc ⟨hb, ha'⟩
    exact ⟨x, hx, hfx⟩

theorem sc (a b : ℝ) (hab : a < b) (h : qb.eval a * qb.eval b < 0) : ∃ x, (a < x ∧ x < b) ∧ qb.IsRoot x := by
  obtain ⟨x, hx, h0⟩ := root_between hab h
  exact ⟨x, hx, h0⟩

/-- **The twelve orbit-b roots, placed.** Two below `−2`, eight inside `(−2, 2)`, two above `2`; six negative, six positive;
and every real root of `Q_b` is one of the twelve. -/
theorem orbitB_roots : ∃ x : Fin 12 → ℝ, StrictMono x ∧ (∀ i, qb.IsRoot (x i)) ∧
    (∀ y : ℝ, qb.IsRoot y → ∃ i, x i = y) ∧
    (∀ i : Fin 12, (i : ℕ) < 2 ∨ 10 ≤ (i : ℕ) → 2 < |x i|) ∧
    (∀ i : Fin 12, 2 ≤ (i : ℕ) → (i : ℕ) < 10 → |x i| < 2) ∧
    (∀ i : Fin 12, (i : ℕ) < 6 → x i < 0) ∧ (∀ i : Fin 12, 6 ≤ (i : ℕ) → 0 < x i) ∧ (∀ i, |x i| < 3) := by
  obtain ⟨x0, ⟨a0, b0⟩, r0⟩ := sc (-3) (-5/2) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x1, ⟨a1, b1⟩, r1⟩ := sc (-5/2) (-2) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x2, ⟨a2, b2⟩, r2⟩ := sc (-2) (-5/4) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x3, ⟨a3, b3⟩, r3⟩ := sc (-5/4) (-1) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x4, ⟨a4, b4⟩, r4⟩ := sc (-1) (-1/2) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x5, ⟨a5, b5⟩, r5⟩ := sc (-1/2) 0 (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x6, ⟨a6, b6⟩, r6⟩ := sc 0 1 (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x7, ⟨a7, b7⟩, r7⟩ := sc 1 (79/50) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x8, ⟨a8, b8⟩, r8⟩ := sc (79/50) (17/10) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x9, ⟨a9, b9⟩, r9⟩ := sc (17/10) 2 (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x10, ⟨a10, b10⟩, r10⟩ := sc 2 (5/2) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x11, ⟨a11, b11⟩, r11⟩ := sc (5/2) 3 (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  set x : Fin 12 → ℝ := ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] with hxdef
  have hmono : StrictMono x := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [x] <;> linarith
  have hroot : ∀ i, qb.IsRoot (x i) := by
    intro i
    fin_cases i <;> simp [x] <;> assumption
  refine ⟨x, hmono, hroot, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    set s : Multiset ℝ := (List.ofFn x : Multiset ℝ) with hs
    have hnd : s.Nodup := Multiset.coe_nodup.2 (List.nodup_ofFn.2 hmono.injective)
    have hle : s ≤ qb.roots := by
      refine (Multiset.le_iff_subset hnd).2 fun z hz => ?_
      rw [hs, Multiset.mem_coe, List.mem_ofFn] at hz
      obtain ⟨i, rfl⟩ := hz
      exact (mem_roots qb_ne_zero).2 (hroot i)
    have hcard : qb.roots.card ≤ s.card := by
      have h1 := card_roots' qb
      rw [qb_natDegree] at h1
      simpa [hs] using h1
    have heq : s = qb.roots := Multiset.eq_of_le_of_card_le hle hcard
    have hy' : y ∈ s := by rw [heq]; exact (mem_roots qb_ne_zero).2 hy
    rw [hs, Multiset.mem_coe, List.mem_ofFn] at hy'
    exact hy'
  · intro i hi
    fin_cases i <;> simp [x] at hi ⊢ <;>
      first
      | exact lt_abs.2 (Or.inr (by linarith))
      | exact lt_abs.2 (Or.inl (by linarith))
  · intro i hi1 hi2
    fin_cases i <;> simp [x] at hi1 hi2 ⊢ <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
  · intro i hi
    fin_cases i <;> simp [x] at hi ⊢ <;> linarith
  · intro i hi
    fin_cases i <;> simp [x] at hi ⊢ <;> linarith
  · intro i
    fin_cases i <;> simp [x] <;> exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ## Every eigenvalue of `B₂(167)` sits at a root of `(T − 3)(T² + T − 1)Q_b` -/

open RH.Connect.BrandtCharpoly

/-- The real form of `B₂(167)`. -/
def BR : Matrix (Fin 15) (Fin 15) ℝ := (Int.castRingHom ℝ).mapMatrix brandt167

/-- Horner on an eigenvector: the tree's `evalMat` acts on an eigenvector of `B` by Horner at its eigenvalue. -/
theorem foldl_eigen (cs : List ℤ) (v : Fin 15 → ℝ) (t : ℝ) (hv : BR *ᵥ v = t • v) :
    ∀ (A : Matrix (Fin 15) (Fin 15) ℤ) (a : ℝ), (Int.castRingHom ℝ).mapMatrix A *ᵥ v = a • v →
      (Int.castRingHom ℝ).mapMatrix (cs.foldl (fun acc c => acc * brandt167 + c • (1 : Matrix (Fin 15) (Fin 15) ℤ)) A) *ᵥ v
        = (cs.foldl (fun (acc : ℝ) (c : ℤ) => acc * t + (c : ℝ)) a) • v := by
  induction cs with
  | nil => intro A a h; simpa using h
  | cons c cs ih =>
    intro A a h
    simp only [List.foldl_cons]
    apply ih
    rw [map_add, map_mul, map_zsmul, map_one, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    change _ *ᵥ (BR *ᵥ v) + _ = _
    rw [hv, Matrix.mulVec_smul, h, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, add_smul]
    congr 1
    · rw [mul_comm]
    · rw [Int.cast_smul_eq_zsmul]

theorem horner_qb (t : ℝ) : qbCoeffs.foldl (fun (acc : ℝ) (c : ℤ) => acc * t + (c : ℝ)) 0 = qb.eval t := by
  rw [qb_eval]
  simp [qbCoeffs]
  ring

/-- **Every real eigenvalue of `B₂(167)` is a root of `(T − 3)(T² + T − 1)Q_b`**, from the tree's kernel-checked annihilation. -/
theorem eigen_root (v : Fin 15 → ℝ) (t : ℝ) (hv0 : v ≠ 0) (hv : BR *ᵥ v = t • v) :
    (t - 3) * (t ^ 2 + t - 1) * qb.eval t = 0 := by
  have hann := congrArg (fun M => (Int.castRingHom ℝ).mapMatrix M *ᵥ v) charpoly_factor_annihilates_vendored
  simp only [map_mul, map_zero, Matrix.zero_mulVec] at hann
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hann
  have h3 : (Int.castRingHom ℝ).mapMatrix (evalMat qbCoeffs brandt167) *ᵥ v = qb.eval t • v := by
    rw [← horner_qb]
    exact foldl_eigen qbCoeffs v t hv 0 0 (by simp)
  have h2 : (Int.castRingHom ℝ).mapMatrix (brandt167 * brandt167 + brandt167 - 1) *ᵥ v = (t ^ 2 + t - 1) • v := by
    rw [map_sub, map_add, map_mul, map_one, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    change BR *ᵥ (BR *ᵥ v) + BR *ᵥ v - 1 *ᵥ v = _
    rw [hv, Matrix.mulVec_smul, hv, Matrix.one_mulVec, smul_smul, sub_smul, add_smul, one_smul, sq]
  have h1 : (Int.castRingHom ℝ).mapMatrix (brandt167 - 3 • 1) *ᵥ v = (t - 3) • v := by
    rw [map_sub, map_nsmul, map_one, Matrix.sub_mulVec]
    change BR *ᵥ v - _ = _
    rw [hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
    norm_num
    ext i
    simp
  simp only [h3, Matrix.mulVec_smul, h2, h1, smul_smul] at hann
  rcases smul_eq_zero.1 hann with h | h
  · rw [← h]; ring
  · exact absurd h hv0

/-- **No eigenvalue of `B₂(167)` sits on the isogeny threshold `|λ| = 2`.** -/
theorem no_eigenvalue_on_threshold (v : Fin 15 → ℝ) (t : ℝ) (hv0 : v ≠ 0) (hv : BR *ᵥ v = t • v) : |t| ≠ 2 := by
  intro ht
  have h := eigen_root v t hv0 hv
  rw [qb_eval] at h
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.1 ht with rfl | rfl <;> norm_num at h

/-- **Every real eigenvalue of `B₂(167)` is the photon `3`, a golden root, or one of the twelve placed orbit-b roots**:
two below `−2`, eight inside `(−2, 2)`, two above `2`. -/
theorem eigenvalue_places : ∃ x : Fin 12 → ℝ, StrictMono x ∧ (∀ i, qb.IsRoot (x i)) ∧
    (∀ i : Fin 12, (i : ℕ) < 2 ∨ 10 ≤ (i : ℕ) → 2 < |x i|) ∧
    (∀ i : Fin 12, 2 ≤ (i : ℕ) → (i : ℕ) < 10 → |x i| < 2) ∧
    (∀ i : Fin 12, (i : ℕ) < 6 → x i < 0) ∧ (∀ i : Fin 12, 6 ≤ (i : ℕ) → 0 < x i) ∧
    ∀ (v : Fin 15 → ℝ) (t : ℝ), v ≠ 0 → BR *ᵥ v = t • v → t = 3 ∨ t ^ 2 + t - 1 = 0 ∨ ∃ i, x i = t := by
  obtain ⟨x, hm, hr, hall, hout, hin, hneg, hpos, -⟩ := orbitB_roots
  refine ⟨x, hm, hr, hout, hin, hneg, hpos, fun v t hv0 hv => ?_⟩
  have h := eigen_root v t hv0 hv
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left; linarith
    · right; left; exact h
  · right; right; exact hall t h

/-! ## The hexagonal time draws the same line -/

theorem normSq_one_sub_exp (θ : ℝ) : Complex.normSq (1 - Complex.exp (-(θ : ℂ) * Complex.I)) = 2 - 2 * Real.cos θ := by
  have h : Complex.exp (-(θ : ℂ) * Complex.I) = ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- **The resonance window is the isogeny threshold**: at the hexagonal time `t = iπ/6`, `|1 − e^{−iπλ/6}|² < 1` exactly when
`|λ| < 2`, for every `|λ| ≤ 6` (the Brandt spectrum lies in `[−3, 3]`). -/
theorem resonance_window (lam : ℝ) (hl : |lam| ≤ 6) :
    Complex.normSq (1 - Complex.exp (-((Real.pi * lam / 6 : ℝ) : ℂ) * Complex.I)) < 1 ↔ |lam| < 2 := by
  rw [normSq_one_sub_exp]
  have hc : Real.cos (Real.pi * lam / 6) = Real.cos (Real.pi * |lam| / 6) := by
    rcases abs_choice lam with h | h <;> rw [h]
    rw [show Real.pi * -lam / 6 = -(Real.pi * lam / 6) by ring, Real.cos_neg]
  rw [hc]
  have hpi := Real.pi_pos
  have h0 : Real.pi * |lam| / 6 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by nlinarith [abs_nonneg lam]⟩
  have h3 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
  constructor
  · intro h
    by_contra hge
    push_neg at hge
    have hle : Real.pi / 3 ≤ Real.pi * |lam| / 6 := by nlinarith
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h0.2 hle
    rw [Real.cos_pi_div_three] at this
    linarith
  · intro h
    have hlt : Real.pi * |lam| / 6 < Real.pi / 3 := by nlinarith
    have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.1 h3.2 hlt
    rw [Real.cos_pi_div_three] at this
    linarith

end RH.ThesisCh4
