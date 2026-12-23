import Mathlib

/-!
# Lorentz frames in `ℂ^D`

`ℂ^D`, `D = m + 2`, carries the bilinear product `a ⬝ᵥ b`. A vector is Lorentz-real when its component `0` is imaginary and the
others are real; on these vectors the product is the Lorentz form, component `0` being time.

* `Frame σ f`: `σ` is Lorentz-real with `σ·σ = 1`, and `f₀, …, f_m` is a Lorentz-real orthonormal frame of its orthogonal
  complement, `f_a · f_b = ±δ_ab` with the sign `-` for `a = 0`, and `f₀` future-directed.
* `exists_frame`: every such `σ` has one (a reflection carries the standard frame to it).
* `exists_boundary_frame`: a point `s` of the complex sphere with `Re s₀ = |Im s_⊥|` is `σ + i ∑ y_a f_a` for a frame and a real
  `y`, null and future-directed or zero.

Why it is here: in the stereographic chart at `σ` with such a frame the tube of the complex sphere is the flat tube, and `s` is
the point `i y` of its boundary.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open Complex

variable {m : ℕ}

/-- The Lorentz sign: `-1` for time, `1` for space. -/
def eta {n : ℕ} (a : Fin (n + 1)) : ℂ := if a = 0 then -1 else 1

@[simp] theorem eta_zero {n : ℕ} : eta (0 : Fin (n + 1)) = -1 := rfl
@[simp] theorem eta_succ {n : ℕ} (j : Fin n) : eta j.succ = 1 := by simp [eta]
theorem eta_mul_self {n : ℕ} (a : Fin (n + 1)) : eta a * eta a = 1 := by
  refine Fin.cases ?_ (fun j => ?_) a <;> simp
theorem conj_eta {n : ℕ} (a : Fin (n + 1)) : starRingEnd ℂ (eta a) = eta a := by
  refine Fin.cases ?_ (fun j => ?_) a <;> simp

/-- Lorentz-real vectors: time component imaginary, space components real. -/
def LReal (x : Fin (m + 2) → ℂ) : Prop := ∀ i, starRingEnd ℂ (x i) = eta i * x i

theorem LReal.dot {x y : Fin (m + 2) → ℂ} (hx : LReal x) (hy : LReal y) : starRingEnd ℂ (x ⬝ᵥ y) = x ⬝ᵥ y := by
  simp only [dotProduct, map_sum, map_mul, hx _, hy _]
  exact Finset.sum_congr rfl fun i _ => by linear_combination x i * y i * eta_mul_self i

theorem LReal.dot_real {x y : Fin (m + 2) → ℂ} (hx : LReal x) (hy : LReal y) : x ⬝ᵥ y = ((x ⬝ᵥ y).re : ℂ) :=
  (Complex.conj_eq_iff_re.1 (hx.dot hy)).symm

/-- A Lorentz-real orthonormal frame of the complement of `σ`. -/
structure Frame (σ : Fin (m + 2) → ℂ) (f : Fin (m + 1) → Fin (m + 2) → ℂ) : Prop where
  ss : σ ⬝ᵥ σ = 1
  sf : ∀ a, σ ⬝ᵥ f a = 0
  ff : ∀ a b, f a ⬝ᵥ f b = if a = b then eta a else 0
  rs : LReal σ
  rf : ∀ a, LReal (f a)
  fwd : 0 < (Complex.I * f 0 0).re

/-- Completeness of a frame. -/
theorem Frame.complete {σ : Fin (m + 2) → ℂ} {f : Fin (m + 1) → Fin (m + 2) → ℂ} (h : Frame σ f) (i j : Fin (m + 2)) :
    σ i * σ j + ∑ a, eta a * (f a i * f a j) = if i = j then 1 else 0 := by
  let c : Fin (m + 1) → ℂ := Fin.cons Complex.I fun _ => 1
  have hc : ∀ a, c a * c a = eta a := fun a => by refine Fin.cases ?_ (fun j => ?_) a <;> simp [c]
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := Fin.cons σ fun a => c a • f a
  have hM : M * M.transpose = 1 := by
    ext p q
    rw [Matrix.mul_apply']
    change M p ⬝ᵥ M q = _
    refine Fin.cases ?_ (fun a => ?_) p <;> refine Fin.cases ?_ (fun b => ?_) q
    · simpa [M] using h.ss
    · simp [M, h.sf, (Fin.succ_ne_zero _).symm]
    · simp [M, dotProduct_comm (f a) σ, h.sf]
    · simp only [M, Fin.cons_succ, smul_dotProduct, dotProduct_smul, h.ff, smul_eq_mul, Matrix.one_apply, Fin.succ_inj]
      by_cases hab : a = b
      · subst hab; simp only [if_true]; linear_combination eta a * hc a + eta_mul_self a
      · simp [hab]
  have h2 := mul_eq_one_comm.1 hM
  have h3 := congrFun (congrFun h2 i) j
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at h3
  rw [← h3]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : ∀ i, M a.succ i = c a * f a i := fun i => rfl
  rw [show M.transpose i a.succ = M a.succ i from rfl, e, e, ← hc a]; ring

/-- Expansion of a vector in a frame. -/
theorem Frame.expand {σ : Fin (m + 2) → ℂ} {f : Fin (m + 1) → Fin (m + 2) → ℂ} (h : Frame σ f) (x : Fin (m + 2) → ℂ) :
    x = (σ ⬝ᵥ x) • σ + ∑ a, (eta a * (f a ⬝ᵥ x)) • f a := by
  funext i
  have h1 : x i = ∑ j, (if i = j then 1 else 0) * x j := by simp
  rw [h1]
  simp only [← h.complete i, add_mul, Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

/-- The reflection in the hyperplane orthogonal to `w`. -/
noncomputable def refl (w x : Fin (m + 2) → ℂ) : Fin (m + 2) → ℂ := x - (2 * (x ⬝ᵥ w) / (w ⬝ᵥ w)) • w

theorem refl_dot {w : Fin (m + 2) → ℂ} (hw : w ⬝ᵥ w ≠ 0) (x y : Fin (m + 2) → ℂ) : refl w x ⬝ᵥ refl w y = x ⬝ᵥ y := by
  simp only [refl, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm w y]
  field_simp; ring

theorem refl_real {w x : Fin (m + 2) → ℂ} (hw : LReal w) (hx : LReal x) : LReal (refl w x) := by
  intro i
  have h1 := hx.dot hw
  have h2 := hw.dot hw
  simp only [refl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_div₀, h1, h2, hx i, hw i,
    Complex.conj_ofNat]
  ring

/-- **Every Lorentz-real unit vector has a frame.** -/
theorem exists_frame {σ : Fin (m + 2) → ℂ} (hr : LReal σ) (h1 : σ ⬝ᵥ σ = 1) : ∃ f, Frame σ f := by
  -- the standard frame of the unit vector of coordinate `1`
  let o : Fin (m + 2) → ℂ := Pi.single 1 1
  let g : Fin (m + 1) → Fin (m + 2) → ℂ := Fin.cons (Pi.single 0 (-Complex.I)) fun j => Pi.single j.succ.succ 1
  have ho : LReal o := by
    intro i; by_cases hi : i = 1
    · subst hi; simp [o, eta]
    · simp [o, Pi.single_apply, hi]
  have hg : ∀ a, LReal (g a) := by
    intro a i
    refine Fin.cases ?_ (fun j => ?_) a
    · by_cases hi : i = 0
      · subst hi; simp [g]
      · simp [g, Pi.single_apply, hi]
    · by_cases hi : i = j.succ.succ
      · subst hi; simp [g]
      · simp [g, Pi.single_apply, hi]
  have hoo : o ⬝ᵥ o = 1 := by simp [o]
  have hog : ∀ a, o ⬝ᵥ g a = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [o, g]
    · have : (1 : Fin (m + 2)) ≠ j.succ.succ := by
        rw [show (1 : Fin (m + 2)) = Fin.succ 0 from rfl]; exact fun h => (Fin.succ_ne_zero j) (Fin.succ_injective _ h).symm
      simp [o, g, Pi.single_apply, this]
  have hgg : ∀ a b, g a ⬝ᵥ g b = if a = b then eta a else 0 := by
    intro a b
    refine Fin.cases ?_ (fun j => ?_) a <;> refine Fin.cases ?_ (fun k => ?_) b
    · simp [g]
    · simp [g, (Fin.succ_ne_zero _).symm]
    · simp [g]
    · by_cases hjk : j = k
      · subst hjk; simp [g]
      · have : (j.succ.succ : Fin (m + 2)) ≠ k.succ.succ := fun h => hjk (Fin.succ_injective _ (Fin.succ_injective _ h))
        simp [g, Pi.single_apply, hjk, this]
  -- choose the sign so that the reflection is defined
  obtain ⟨δ, hδ, hne⟩ : ∃ δ : ℝ, δ * δ = 1 ∧ (σ - (δ : ℂ) • o) ⬝ᵥ (σ - (δ : ℂ) • o) ≠ 0 := by
    have e : ∀ δ : ℝ, δ * δ = 1 → (σ - (δ : ℂ) • o) ⬝ᵥ (σ - (δ : ℂ) • o) = 2 - 2 * δ * (σ ⬝ᵥ o) := by
      intro δ hδ
      have : (δ : ℂ) * δ = 1 := by exact_mod_cast hδ
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm o σ, h1, hoo]
      linear_combination this
    by_cases h : σ ⬝ᵥ o = 1
    · refine ⟨-1, by norm_num, ?_⟩
      rw [e _ (by norm_num), h]; norm_num
    · refine ⟨1, by norm_num, ?_⟩
      rw [e _ (by norm_num)]
      intro h'; apply h; push_cast at h'; linear_combination -(1 / 2) * h'
  set w := σ - (δ : ℂ) • o with hw
  have hδc : (δ : ℂ) * δ = 1 := by exact_mod_cast hδ
  have hwr : LReal w := by
    intro i
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hr i, ho i, Complex.conj_ofReal]; ring
  have hRo : refl w ((δ : ℂ) • o) = σ := by
    have e1 : ((δ : ℂ) • o) ⬝ᵥ w = -(w ⬝ᵥ w) / 2 := by
      simp only [hw, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm o σ, h1, hoo]
      linear_combination -(1 / 2) * hδc
    rw [refl, e1]
    have : 2 * (-(w ⬝ᵥ w) / 2) / (w ⬝ᵥ w) = -1 := by field_simp
    rw [this]; funext i; simp [hw]
  let f' : Fin (m + 1) → Fin (m + 2) → ℂ := fun a => refl w (g a)
  have hf's : ∀ a, σ ⬝ᵥ f' a = 0 := by
    intro a
    have := refl_dot hne ((δ : ℂ) • o) (g a)
    rw [hRo, smul_dotProduct, hog, smul_zero] at this; exact this
  have hf'f : ∀ a b, f' a ⬝ᵥ f' b = if a = b then eta a else 0 := fun a b => by rw [refl_dot hne, hgg]
  have hf'r : ∀ a, LReal (f' a) := fun a => refl_real hwr (hg a)
  -- `f'₀` is timelike, so its time component is not zero
  have him : (f' 0 0).re = 0 := by
    have := congrArg Complex.re (hf'r 0 0)
    simp at this; linarith
  have ht : (Complex.I * f' 0 0).re ≠ 0 := by
    intro h
    have h0 : f' 0 0 = 0 := Complex.ext him (by simpa using h)
    have h2 := congrArg Complex.re (hf'f 0 0)
    rw [dotProduct, Fin.sum_univ_succ, h0] at h2
    simp only [mul_zero, zero_add, if_true, eta_zero, Complex.re_sum, Complex.neg_re, Complex.one_re] at h2
    have h3 : 0 ≤ ∑ j : Fin (m + 1), (f' 0 j.succ * f' 0 j.succ).re := by
      refine Finset.sum_nonneg fun j _ => ?_
      have := congrArg Complex.im (hf'r 0 j.succ)
      simp at this
      have h4 : (f' 0 j.succ).im = 0 := by linarith
      rw [Complex.mul_re, h4]; nlinarith [sq_nonneg (f' 0 j.succ).re]
    linarith
  -- fix the time orientation
  obtain ⟨τ, hτ, hτf⟩ : ∃ τ : ℝ, τ * τ = 1 ∧ 0 < (Complex.I * ((τ : ℂ) * f' 0 0)).re := by
    rcases lt_or_gt_of_ne ht with h | h
    · exact ⟨-1, by norm_num, by simp at h ⊢; linarith⟩
    · exact ⟨1, by norm_num, by simpa using h⟩
  have hτc : (τ : ℂ) * τ = 1 := by exact_mod_cast hτ
  let d : Fin (m + 1) → ℂ := Fin.cons (τ : ℂ) fun _ => 1
  have hdd : ∀ a, d a * d a = 1 := fun a => by refine Fin.cases ?_ (fun j => ?_) a <;> simp [d, hτc]
  have hdr : ∀ a, starRingEnd ℂ (d a) = d a := fun a => by refine Fin.cases ?_ (fun j => ?_) a <;> simp [d]
  refine ⟨fun a => d a • f' a, h1, fun a => by rw [dotProduct_smul, hf's, smul_zero], fun a b => ?_, hr, fun a i => ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, hf'f, smul_eq_mul, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp only [if_true]; linear_combination eta a * hdd a
    · simp [hab]
  · simp only [Pi.smul_apply, smul_eq_mul, map_mul, hdr a, hf'r a i]; ring
  · simpa [d] using hτf

/-- **The boundary points of the tube of the complex sphere, in a frame.** -/
theorem exists_boundary_frame {s : Fin (m + 2) → ℂ} (h1 : ∑ i, s i ^ 2 = 1) (h0 : 0 ≤ (s 0).re)
    (hb : ∑ j : Fin (m + 1), (s j.succ).im ^ 2 = (s 0).re ^ 2) :
    ∃ (σ : Fin (m + 2) → ℂ) (f : Fin (m + 1) → Fin (m + 2) → ℂ) (y : Fin (m + 1) → ℝ), Frame σ f ∧ 0 ≤ y 0 ∧
      ∑ j : Fin m, y j.succ ^ 2 = y 0 ^ 2 ∧ s = σ + ∑ a, (Complex.I * (y a : ℂ)) • f a := by
  let σ : Fin (m + 2) → ℂ := Fin.cons (Complex.I * (s 0).im) fun j => ((s j.succ).re : ℂ)
  let z : Fin (m + 2) → ℂ := Fin.cons (-Complex.I * (s 0).re) fun j => ((s j.succ).im : ℂ)
  have hsz : s = σ + Complex.I • z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [σ, z, Pi.add_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul]
      apply Complex.ext <;> simp
    · simp only [σ, z, Pi.add_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
      apply Complex.ext <;> simp
  have hσr : LReal σ := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [σ]
  have hzr : LReal z := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [z]
  have e1 : ∀ z : ℂ, (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := fun z => by rw [sq, Complex.mul_re]; ring
  have e2 : ∀ z : ℂ, (z ^ 2).im = 2 * (z.re * z.im) := fun z => by rw [sq, Complex.mul_im]; ring
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  rw [Fin.sum_univ_succ, Complex.add_re, Complex.re_sum] at hre
  rw [Fin.sum_univ_succ, Complex.add_im, Complex.im_sum] at him
  simp only [e1, e2, Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.one_re, Complex.one_im] at hre him
  have hσσ : σ ⬝ᵥ σ = 1 := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [σ, Fin.cons_zero, Fin.cons_succ]
    have : -(s 0).im ^ 2 + ∑ j : Fin (m + 1), (s j.succ).re ^ 2 = 1 := by linarith
    have h : ((-(s 0).im ^ 2 + ∑ j : Fin (m + 1), (s j.succ).re ^ 2 : ℝ) : ℂ) = 1 := by rw [this]; simp
    push_cast at h
    rw [← h]
    congr 1
    · linear_combination ((s 0).im : ℂ) ^ 2 * Complex.I_sq
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hσz : σ ⬝ᵥ z = 0 := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [σ, z, Fin.cons_zero, Fin.cons_succ]
    have : (s 0).re * (s 0).im + ∑ j : Fin (m + 1), (s j.succ).re * (s j.succ).im = 0 := by linarith
    have h : (((s 0).re * (s 0).im + ∑ j : Fin (m + 1), (s j.succ).re * (s j.succ).im : ℝ) : ℂ) = 0 := by rw [this]; simp
    push_cast at h
    linear_combination h - ((s 0).re : ℂ) * (s 0).im * Complex.I_sq
  have hzz : z ⬝ᵥ z = 0 := by
    rw [dotProduct, Fin.sum_univ_succ]
    simp only [z, Fin.cons_zero, Fin.cons_succ]
    have h : ((∑ j : Fin (m + 1), (s j.succ).im ^ 2 : ℝ) : ℂ) = (((s 0).re ^ 2 : ℝ) : ℂ) := by rw [hb]
    push_cast at h
    have h' : ∑ j : Fin (m + 1), ((s j.succ).im : ℂ) * ((s j.succ).im : ℂ) = ((s 0).re : ℂ) ^ 2 := by
      rw [← h]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [h']; linear_combination ((s 0).re : ℂ) ^ 2 * Complex.I_sq
  obtain ⟨f, hf⟩ := exists_frame hσr hσσ
  let y : Fin (m + 1) → ℝ := fun a => (eta a * (f a ⬝ᵥ z)).re
  have hyc : ∀ a, (y a : ℂ) = eta a * (f a ⬝ᵥ z) := fun a => by
    refine Complex.conj_eq_iff_re.1 ?_
    rw [map_mul, conj_eta, (hf.rf a).dot hzr]
  have hz : z = ∑ a, (y a : ℂ) • f a := by
    have := hf.expand z
    rw [hσz, zero_smul, zero_add] at this
    simp only [hyc]; exact this
  refine ⟨σ, f, y, hf, ?_, ?_, ?_⟩
  · -- future-directed: the reversed Cauchy inequality
    have hy0 : y 0 = -(f 0 ⬝ᵥ z).re := by simp [y]
    rw [hy0, dotProduct, Fin.sum_univ_succ, Complex.add_re, Complex.re_sum]
    have hf0 : (f 0 0).re = 0 := by
      have := congrArg Complex.re (hf.rf 0 0); simp at this; linarith
    have hfj : ∀ j : Fin (m + 1), (f 0 j.succ).im = 0 := fun j => by
      have := congrArg Complex.im (hf.rf 0 j.succ); simp at this; linarith
    have hff := congrArg Complex.re (hf.ff 0 0)
    rw [dotProduct, Fin.sum_univ_succ, Complex.add_re, Complex.re_sum] at hff
    simp only [Complex.mul_re, hf0, hfj, if_true, eta_zero, Complex.neg_re, Complex.one_re, mul_zero, sub_zero, zero_sub] at hff
    have hfwd := hf.fwd
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at hfwd
    simp only [z, Fin.cons_zero, Fin.cons_succ, Complex.mul_re, Complex.mul_im, hf0, hfj, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, zero_sub, neg_zero, zero_add,
      add_zero, one_mul]
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin (m + 1) => (f 0 j.succ).re) fun j => (s j.succ).im
    rw [hb] at hc
    have h5 : ∑ j : Fin (m + 1), (f 0 j.succ).re * (s j.succ).im ≤ -(f 0 0).im * (s 0).re := by
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hfwd.le h0) |>.2
      refine hc.trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : ∑ j : Fin (m + 1), (f 0 j.succ).re ^ 2 = ∑ j : Fin (m + 1), (f 0 j.succ).re * (f 0 j.succ).re :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [this]; nlinarith
    nlinarith
  · have h2 : z ⬝ᵥ z = ∑ a, eta a * (y a : ℂ) ^ 2 := by
      conv_lhs => rw [hz]
      simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hf.ff, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hzz, Fin.sum_univ_succ] at h2
    simp only [eta_zero, eta_succ, one_mul] at h2
    have h3 : ((∑ j : Fin m, y j.succ ^ 2 : ℝ) : ℂ) = ((y 0 ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination -h2
    exact_mod_cast h3
  · conv_lhs => rw [hsz, hz, Finset.smul_sum]
    simp only [smul_smul]

end RH.RotorLeeYang
