import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# The energy of a filled sea in a weak field, to second order

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics.

Tom, 2026-12-29: "prove the perturbation theory step so it's not put in".

A sea of electrons fills every state of negative energy, so its energy is the sum of the negative eigenvalues of the one-electron energy matrix.
* `seaEnergy`: that sum. `low`: the projection onto the negative states, and what is needed of it.
* **`second_order`**: let the matrix be `W diag(λ) W* + tB`, with no `λ` zero. As `t → 0` the sea's energy is `Σ_{λ<0} λ + t Σ_{λ<0} (W*BW)_{ii} − t² S + o(t²)`, with
  `S = ½ Σ |(W*BW)_{ik}|²/(|λ_i| + |λ_k|)` over the pairs with `λ_i`, `λ_k` of opposite sign: each full state with each empty one, once, by the square of what joins them over the difference of their energies.
  The full states push each other about as well, and that drops out.

**How it goes.** No series and no derivative of an eigenvector. The projection `G` onto the negative states of the matrix at `t` commutes with it; that gives the entries of `G` between a full and an empty state exactly, `(λ_i − λ_k) G_ik = t (GB − BG)_ik`. That the
energies of `G`'s states are negative, and the others' positive, gives that `G` is near the full states; and `G² = G` gives the rest to second order.

**Triviality check.** Second-order perturbation theory for a finite matrix is classical (Rayleigh, Schrödinger; Kato for the sum over a group of levels). It is proved here because the running of `α` rests on it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Matrix Finset Filter Topology
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The energy of the filled sea**: the sum of the negative eigenvalues. -/
def seaEnergy {H : Matrix n n ℂ} (hH : H.IsHermitian) : ℝ := ∑ i, min (hH.eigenvalues i) 0

/-- What is needed of the projection onto the negative states. -/
structure Low (H G : Matrix n n ℂ) : Prop where
  herm : G.IsHermitian
  idem : G * G = G
  comm : H * G = G * H
  neg : (-(H * G)).PosSemidef
  pos : (H * (1 - G)).PosSemidef

/-- The projection onto the negative states. -/
def low {H : Matrix n n ℂ} (hH : H.IsHermitian) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => if hH.eigenvalues i < 0 then (1 : ℂ) else 0) * star (hH.eigenvectorUnitary : Matrix n n ℂ)

theorem as_diag {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun i => (hH.eigenvalues i : ℂ)) * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  have h := hH.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using h

theorem conj_mul (U : unitaryGroup n ℂ) (X Y : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) * ((U : Matrix n n ℂ) * Y * star (U : Matrix n n ℂ)) = (U : Matrix n n ℂ) * (X * Y) * star (U : Matrix n n ℂ) := by
  have h : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  calc _ = (U : Matrix n n ℂ) * X * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * Y * star (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem conj_trace (U : unitaryGroup n ℂ) (X : Matrix n n ℂ) : ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)).trace = X.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

theorem conj_pos (U : unitaryGroup n ℂ) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) : ((U : Matrix n n ℂ) * diagonal (fun i => (d i : ℂ)) * star (U : Matrix n n ℂ)).PosSemidef := by
  have h : (diagonal (fun i => (d i : ℂ))).PosSemidef := PosSemidef.diagonal fun i => by
    change (0 : ℂ) ≤ (d i : ℂ); exact_mod_cast hd i
  exact h.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

theorem low_is {H : Matrix n n ℂ} (hH : H.IsHermitian) : Low H (low hH) ∧ (H * low hH).trace.re = seaEnergy hH := by
  set U := hH.eigenvectorUnitary with hU
  set μ := hH.eigenvalues with hμ
  have hd := as_diag hH
  rw [← hU, ← hμ] at hd
  have hG : low hH = (U : Matrix n n ℂ) * diagonal (fun i => if μ i < 0 then (1 : ℂ) else 0) * star (U : Matrix n n ℂ) := rfl
  have h1 : (1 : Matrix n n ℂ) = (U : Matrix n n ℂ) * diagonal (fun _ => (1 : ℂ)) * star (U : Matrix n n ℂ) := by
    rw [show (fun _ : n => (1 : ℂ)) = 1 from rfl, diagonal_one', Matrix.mul_one]; exact (mem_unitaryGroup_iff.1 U.2).symm
  have hHG : H * low hH = (U : Matrix n n ℂ) * diagonal (fun i => ((min (μ i) 0 : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    rw [hG]; conv_lhs => rw [hd]
    rw [conj_mul, diagonal_mul_diagonal]
    congr 3; funext i
    by_cases h : μ i < 0
    · simp [h, min_eq_left h.le]
    · simp [h, min_eq_right (not_lt.1 h)]
  have hGH : low hH * H = (U : Matrix n n ℂ) * diagonal (fun i => ((min (μ i) 0 : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    rw [hG]; conv_lhs => rw [hd]
    rw [conj_mul, diagonal_mul_diagonal]
    congr 3; funext i
    by_cases h : μ i < 0
    · simp [h, min_eq_left h.le]
    · simp [h, min_eq_right (not_lt.1 h)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hG, IsHermitian, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 3; funext i; by_cases h : μ i < 0 <;> simp [h]
  · rw [hG, conj_mul, diagonal_mul_diagonal]
    congr 3; funext i; by_cases h : μ i < 0 <;> simp [h]
  · rw [hHG, hGH]
  · have h := conj_pos U (d := fun i => -min (μ i) 0) fun i => by simp
    convert h using 1
    rw [hHG, ← Matrix.neg_mul, ← Matrix.mul_neg, diagonal_neg]
    congr 3; funext i; exact (Complex.ofReal_neg _).symm
  · have h := conj_pos U (d := fun i => max (μ i) 0) fun i => le_max_right _ _
    convert h using 1
    rw [Matrix.mul_sub, Matrix.mul_one, hHG]
    conv_lhs => rw [hd]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    congr 3; funext i
    rw [← Complex.ofReal_sub]; congr 1
    rcases le_total (μ i) 0 with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h]
  · rw [hHG, conj_trace, trace_diagonal, seaEnergy, Complex.re_sum]
    exact sum_congr rfl fun i _ => Complex.ofReal_re _

/-! ## Projections, entry by entry -/

section Entries

variable {G : Matrix n n ℂ}

theorem herm_norm (h : G.IsHermitian) (i k : n) : ‖G i k‖ = ‖G k i‖ := by rw [← h.apply i k, norm_star]

theorem proj_diag (h : G.IsHermitian) (h2 : G * G = G) (i : n) : G i i = ((∑ k, ‖G i k‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [← h2, Matrix.mul_apply]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [← h.apply k i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem proj_diag_re (h : G.IsHermitian) (h2 : G * G = G) (i : n) : (G i i).re = ∑ k, ‖G i k‖ ^ 2 := by rw [proj_diag h h2, Complex.ofReal_re]

theorem proj_diag_im (h : G.IsHermitian) (h2 : G * G = G) (i : n) : G i i = ((G i i).re : ℂ) := by rw [proj_diag_re h h2]; exact proj_diag h h2 i

theorem other_herm (h : G.IsHermitian) : (1 - G).IsHermitian := isHermitian_one.sub h

theorem other_idem (h2 : G * G = G) : (1 - G) * (1 - G) = 1 - G := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, h2, sub_self, sub_zero]

theorem proj_cs (h : G.IsHermitian) (h2 : G * G = G) (i k : n) : ‖G i k‖ ^ 2 ≤ (G i i).re * (G k k).re := by
  rw [proj_diag_re h h2, proj_diag_re h h2]
  have h3 : ‖G i k‖ ≤ ∑ l, ‖G i l‖ * ‖G k l‖ := by
    conv_lhs => rw [← h2, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    rw [norm_mul, herm_norm h l k]
  exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem proj_le_one (h : G.IsHermitian) (h2 : G * G = G) (i : n) : 0 ≤ (G i i).re ∧ (G i i).re ≤ 1 := by
  have h3 := proj_diag_re h h2 i
  have h4 := proj_diag_re (other_herm h) (other_idem h2) i
  rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h4
  exact ⟨by rw [h3]; positivity, by have : 0 ≤ ∑ k, ‖(1 - G) i k‖ ^ 2 := by positivity
                                    linarith⟩

theorem proj_entry (h : G.IsHermitian) (h2 : G * G = G) (i k : n) : ‖G i k‖ ≤ 1 := by
  have h3 := proj_cs h h2 i k
  obtain ⟨a, b⟩ := proj_le_one h h2 i
  obtain ⟨c, d⟩ := proj_le_one h h2 k
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h3.trans (mul_le_one₀ b c d))

/-- How far the state `i` has strayed: what is missing of a full one, what is there of an empty one. -/
def stray (e : n → ℝ) (G : Matrix n n ℂ) (i : n) : ℝ := if e i < 0 then 1 - (G i i).re else (G i i).re

variable {e : n → ℝ}

theorem stray_nonneg (h : G.IsHermitian) (h2 : G * G = G) (i : n) : 0 ≤ stray e G i := by
  obtain ⟨a, b⟩ := proj_le_one h h2 i
  unfold stray; split_ifs <;> linarith

theorem stray_sum (h : G.IsHermitian) (h2 : G * G = G) (i : n) : stray e G i * (1 - stray e G i) = ∑ k ∈ univ.erase i, ‖G i k‖ ^ 2 := by
  have h3 := proj_diag_re h h2 i
  rw [← add_sum_erase _ _ (mem_univ i)] at h3
  have h4 : ‖G i i‖ ^ 2 = (G i i).re ^ 2 := by
    conv_lhs => rw [proj_diag_im h h2 i]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h4] at h3
  unfold stray; split_ifs <;> linear_combination h3

/-- Between two full states, or two empty ones. -/
theorem stray_cs (h : G.IsHermitian) (h2 : G * G = G) {i k : n} (hik : i ≠ k) (hs : (e i < 0) ↔ (e k < 0)) : ‖G i k‖ ^ 2 ≤ stray e G i * stray e G k := by
  unfold stray
  by_cases hi : e i < 0
  · rw [if_pos hi, if_pos (hs.1 hi)]
    have h3 := proj_cs (other_herm h) (other_idem h2) i k
    simpa [Matrix.sub_apply, Matrix.one_apply_ne hik] using h3
  · rw [if_neg hi, if_neg fun h => hi (hs.2 h)]
    exact proj_cs h h2 i k

end Entries

/-! ## The entries for a small `t` -/

section Small

variable {e : n → ℝ} {B : Matrix n n ℂ} {G : Matrix n n ℂ} {t : ℝ}

/-- The matrix at `t`. -/
def at_ (e : n → ℝ) (B : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := diagonal (fun i => (e i : ℂ)) + (t : ℂ) • B

theorem at_mul (X : Matrix n n ℂ) (i k : n) : (at_ e B t * X) i k = e i * X i k + t * (B * X) i k := by
  rw [at_, Matrix.add_mul, Matrix.add_apply, diagonal_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

theorem mul_at (X : Matrix n n ℂ) (i k : n) : (X * at_ e B t) i k = X i k * e k + t * (X * B) i k := by
  rw [at_, Matrix.mul_add, Matrix.add_apply, mul_diagonal, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

/-- **Between a full and an empty state** the projection's entry is known from its commuting. -/
theorem entry_eq (h : Low (at_ e B t) G) (i k : n) : ((e i - e k : ℝ) : ℂ) * G i k = t * ((G * B) i k - (B * G) i k) := by
  have h1 := congrFun (congrFun h.comm i) k
  rw [at_mul, mul_at] at h1
  push_cast; linear_combination h1

/-- A bound of `B`. -/
def size (B : Matrix n n ℂ) : ℝ := ∑ i, ∑ k, ‖B i k‖

theorem size_mul (B : Matrix n n ℂ) (hG : ∀ i k, ‖G i k‖ ≤ 1) (i k : n) : ‖(B * G) i k‖ ≤ size B := by
  rw [Matrix.mul_apply]
  calc ‖∑ l, B i l * G l k‖ ≤ ∑ l, ‖B i l‖ := (norm_sum_le _ _).trans (sum_le_sum fun l _ => by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hG l k))
    _ ≤ size B := single_le_sum (f := fun i => ∑ k, ‖B i k‖) (fun _ _ => by positivity) (mem_univ i)

theorem size_entry (B : Matrix n n ℂ) (i k : n) : ‖B i k‖ ≤ size B :=
  (single_le_sum (f := fun k => ‖B i k‖) (fun _ _ => norm_nonneg _) (mem_univ k)).trans (single_le_sum (f := fun i => ∑ k, ‖B i k‖) (fun _ _ => by positivity) (mem_univ i))

/-- **Few states stray**: at most in the measure of `t`. -/
theorem stray_small (h : Low (at_ e B t) G) (he : ∀ i, e i ≠ 0) (i : n) : |e i| * stray e G i ≤ |t| * (2 * size B) := by
  have hb := size_mul B (proj_entry h.herm h.idem) i i
  have hb2 := size_entry B i i
  unfold stray
  rcases lt_or_gt_of_ne (he i) with hi | hi
  · rw [if_pos hi, abs_of_neg hi]
    have h1 := (Complex.le_def.1 (h.pos.diag_nonneg (i := i))).1
    rw [at_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.sub_apply] at h1
    simp only [Complex.zero_re, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re] at h1
    have h2 : t * ((B i i).re - ((B * G) i i).re) ≤ |t| * (2 * size B) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := Complex.abs_re_le_norm (B i i); have := Complex.abs_re_le_norm ((B * G) i i)
      calc |(B i i).re - ((B * G) i i).re| ≤ |(B i i).re| + |((B * G) i i).re| := abs_sub _ _
        _ ≤ 2 * size B := by linarith
    linarith
  · rw [if_neg (not_lt.2 hi.le), abs_of_pos hi]
    have h1 := (Complex.le_def.1 (h.neg.diag_nonneg (i := i))).1
    rw [Matrix.neg_apply, at_mul] at h1
    simp only [Complex.zero_re, Complex.neg_re, Complex.add_re, Complex.re_ofReal_mul] at h1
    have h0 : 0 ≤ size B := (norm_nonneg _).trans hb
    have h2 : -(t * ((B * G) i i).re) ≤ |t| * (2 * size B) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := Complex.abs_re_le_norm ((B * G) i i)
      linarith
    linarith

end Small

/-! ## The limit -/

section Limit

variable {e : n → ℝ} {B : Matrix n n ℂ} {G : ℝ → Matrix n n ℂ}

/-- The full states. -/
def full (e : n → ℝ) (i k : n) : ℂ := if i = k then (if e i < 0 then 1 else 0) else 0

theorem stray_lim (he : ∀ i, e i ≠ 0) (h : ∀ t, Low (at_ e B t) (G t)) (i : n) : Tendsto (fun t => stray e (G t) i) (𝓝 0) (𝓝 0) := by
  have hp : 0 < |e i| := abs_pos.2 (he i)
  have h1 : Tendsto (fun t : ℝ => |t| * (2 * size B) / |e i|) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => |t| * (2 * size B) / |e i| := by fun_prop
    simpa using this.tendsto 0
  refine squeeze_zero (fun t => stray_nonneg (h t).herm (h t).idem i) (fun t => ?_) h1
  rw [le_div_iff₀ hp, mul_comm]; exact stray_small (h t) he i

theorem off_lim (he : ∀ i, e i ≠ 0) (h : ∀ t, Low (at_ e B t) (G t)) {i k : n} (hik : i ≠ k) : Tendsto (fun t => G t i k) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun t => ‖G t i k‖ ^ 2) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero (fun t => sq_nonneg _) (fun t => ?_) (stray_lim he h i)
    have h2 := stray_sum (e := e) (h t).herm (h t).idem i
    have h3 := single_le_sum (f := fun k => ‖G t i k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_erase.2 ⟨hik.symm, mem_univ k⟩)
    have h4 := stray_nonneg (e := e) (h t).herm (h t).idem i
    calc ‖G t i k‖ ^ 2 ≤ stray e (G t) i * (1 - stray e (G t) i) := by rw [h2]; exact h3
      _ ≤ stray e (G t) i := by nlinarith
  have h5 := h1.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h5
  exact tendsto_zero_iff_norm_tendsto_zero.2 h5

theorem diag_stray {X : Matrix n n ℂ} (h : X.IsHermitian) (h2 : X * X = X) (i : n) : X i i - full e i i = if e i < 0 then -(stray e X i : ℂ) else (stray e X i : ℂ) := by
  rw [proj_diag_im h h2 i, full, if_pos rfl, stray]
  split_ifs <;> push_cast <;> ring

theorem entry_lim (he : ∀ i, e i ≠ 0) (h : ∀ t, Low (at_ e B t) (G t)) (i k : n) : Tendsto (fun t => G t i k) (𝓝 0) (𝓝 (full e i k)) := by
  by_cases hik : i = k
  · subst hik
    have h1 : Tendsto (fun t => G t i i - full e i i) (𝓝 0) (𝓝 0) := by
      simp only [fun t => diag_stray (e := e) (h t).herm (h t).idem i]
      have h2 : Tendsto (fun t => (stray e (G t) i : ℂ)) (𝓝 0) (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp (stray_lim he h i); simpa [Function.comp_def] using this
      split_ifs
      · simpa using h2.neg
      · exact h2
    simpa using h1.add_const (full e i i)
  · rw [full, if_neg hik]; exact off_lim he h hik

theorem full_mul (B : Matrix n n ℂ) (i k : n) : ∑ l, full e i l * B l k = (if e i < 0 then 1 else 0) * B i k := by
  rw [sum_eq_single i (fun l _ hl => by rw [full, if_neg hl.symm, zero_mul]) (fun h => absurd (mem_univ i) h), full, if_pos rfl]

theorem mul_full (B : Matrix n n ℂ) (i k : n) : ∑ l, B i l * full e l k = B i k * (if e k < 0 then 1 else 0) := by
  rw [sum_eq_single k (fun l _ hl => by rw [full, if_neg hl, mul_zero]) (fun h => absurd (mem_univ k) h), full, if_pos rfl]

/-- What the entry between a full and an empty state goes to, over `t`. -/
theorem cross_lim (he : ∀ i, e i ≠ 0) (h : ∀ t, Low (at_ e B t) (G t)) {i k : n} (hik : e i * e k < 0) :
    Tendsto (fun t : ℝ => G t i k / t) (𝓝[≠] 0) (𝓝 (-B i k / ((|e i| + |e k| : ℝ) : ℂ))) := by
  have h1 : Tendsto (fun t => ((G t * B) i k - (B * G t) i k) / ((e i - e k : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (-B i k / ((|e i| + |e k| : ℝ) : ℂ))) := by
    have h2 : Tendsto (fun t => (G t * B) i k) (𝓝 0) (𝓝 ((if e i < 0 then 1 else 0) * B i k)) := by
      simp only [Matrix.mul_apply, ← full_mul (e := e)]
      exact tendsto_finset_sum _ fun l _ => (entry_lim he h i l).mul_const _
    have h3 : Tendsto (fun t => (B * G t) i k) (𝓝 0) (𝓝 (B i k * (if e k < 0 then 1 else 0))) := by
      simp only [Matrix.mul_apply, ← mul_full (e := e)]
      exact tendsto_finset_sum _ fun l _ => (entry_lim he h l k).const_mul _
    have h4 := ((h2.sub h3).div_const ((e i - e k : ℝ) : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h4.trans (le_of_eq ?_)
    congr 1
    rcases lt_or_gt_of_ne (he i) with hi | hi
    · have hk : 0 < e k := by by_contra hk; nlinarith [mul_nonneg_of_nonpos_of_nonpos hi.le (not_lt.1 hk)]
      rw [if_pos hi, if_neg (not_lt.2 hk.le), abs_of_neg hi, abs_of_pos hk, show e i - e k = -(-e i + e k) by ring, Complex.ofReal_neg, div_neg]; ring
    · have hk : e k < 0 := by by_contra hk; nlinarith [mul_nonneg hi.le (not_lt.1 hk)]
      rw [if_neg (not_lt.2 hi.le), if_pos hk, abs_of_pos hi, abs_of_neg hk, show e i - e k = e i + -e k by ring]; ring
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hne : e i - e k ≠ 0 := fun h0 => by
    have : e i = e k := by linarith
    rw [this] at hik; nlinarith [mul_self_nonneg (e k)]
  have hne' : ((e i - e k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  rw [div_eq_div_iff hne' ht, mul_comm (G t i k), entry_eq (h t)]; ring

/-- The states on the other side of `i`. -/
def across (e : n → ℝ) (i : n) : Finset n := univ.filter fun k => e i * e k < 0

/-- The square of what joins two states, over the square of the difference of their energies. -/
def pull (e : n → ℝ) (B : Matrix n n ℂ) (i : n) : ℝ := ∑ k ∈ across e i, ‖B i k‖ ^ 2 / (|e i| + |e k|) ^ 2

theorem same_side {i k : n} (he : ∀ i, e i ≠ 0) (h : ¬ e i * e k < 0) : (e i < 0) ↔ (e k < 0) := by
  constructor <;> intro h1
  · by_contra h2; exact h (mul_neg_of_neg_of_pos h1 (lt_of_le_of_ne (not_lt.1 h2) (he k).symm))
  · by_contra h2; exact h (mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.1 h2) (he i).symm) h1)

/-- **How far a state strays, to second order.** -/
theorem stray_two (he : ∀ i, e i ≠ 0) (h : ∀ t, Low (at_ e B t) (G t)) (i : n) : Tendsto (fun t => stray e (G t) i / t ^ 2) (𝓝[≠] 0) (𝓝 (pull e B i)) := by
  let σ : ℝ → ℝ := fun t => ∑ k ∈ across e i, ‖G t i k / t‖ ^ 2
  have hσ : Tendsto σ (𝓝[≠] 0) (𝓝 (pull e B i)) := by
    refine tendsto_finset_sum _ fun k hk => ?_
    have h1 := ((cross_lim he h (mem_filter.1 hk).2).norm).pow 2
    refine h1.trans (le_of_eq ?_)
    have h2 : 0 ≤ |e i| + |e k| := by positivity
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg h2, div_pow]
  let τ : ℝ → ℝ := fun t => ∑ k, stray e (G t) k
  have hτ : Tendsto τ (𝓝 0) (𝓝 0) := by simpa using tendsto_finset_sum univ fun k _ => stray_lim he h k
  have hu := stray_lim he h i
  have hden : Tendsto (fun t => 1 - stray e (G t) i - τ t) (𝓝[≠] 0) (𝓝 1) := by
    have := ((hu.const_sub 1).sub hτ).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); simpa using this
  have hupper : Tendsto (fun t => σ t / (1 - stray e (G t) i - τ t)) (𝓝[≠] 0) (𝓝 (pull e B i)) := by
    have h1 := hσ.div hden one_ne_zero
    rw [div_one] at h1; exact h1
  have key : ∀ t : ℝ, t ≠ 0 → σ t * t ^ 2 ≤ stray e (G t) i ∧ stray e (G t) i * (1 - stray e (G t) i - τ t) ≤ σ t * t ^ 2 := fun t ht => by
    have hs := stray_sum (e := e) (h t).herm (h t).idem i
    have h0 := stray_nonneg (e := e) (h t).herm (h t).idem i
    have hsub : across e i ⊆ univ.erase i := fun k hk => by
      refine mem_erase.2 ⟨fun hki => ?_, mem_univ k⟩
      have := (mem_filter.1 hk).2; rw [hki] at this; nlinarith [mul_self_nonneg (e i)]
    have hsplit := sum_sdiff (f := fun k => ‖G t i k‖ ^ 2) hsub
    have hσt : σ t * t ^ 2 = ∑ k ∈ across e i, ‖G t i k‖ ^ 2 := by
      simp only [σ, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [norm_div, Complex.norm_real, div_pow, Real.norm_eq_abs, sq_abs]; field_simp
    have hsame : ∑ k ∈ univ.erase i \ across e i, ‖G t i k‖ ^ 2 ≤ stray e (G t) i * τ t := by
      simp only [τ, mul_sum]
      calc _ ≤ ∑ k ∈ univ.erase i \ across e i, stray e (G t) i * stray e (G t) k := sum_le_sum fun k hk => by
              obtain ⟨h1, h2⟩ := mem_sdiff.1 hk
              exact stray_cs (h t).herm (h t).idem (mem_erase.1 h1).1.symm (same_side he fun h3 => h2 (mem_filter.2 ⟨mem_univ k, h3⟩))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => mul_nonneg h0 (stray_nonneg (h t).herm (h t).idem k)
    have hsame0 : 0 ≤ ∑ k ∈ univ.erase i \ across e i, ‖G t i k‖ ^ 2 := by positivity
    rw [hσt]
    constructor <;> nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hσ hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [le_div_iff₀ (by have : t ≠ 0 := ht; positivity)]; exact (key t ht).1
  · filter_upwards [self_mem_nhdsWithin, hden.eventually (lt_mem_nhds one_pos)] with t ht hd
    have ht2 : 0 < t ^ 2 := by have : t ≠ 0 := ht; positivity
    rw [div_le_div_iff₀ ht2 hd]; exact (key t ht).2

/-- What an entry of the projection goes to, less the full states', over `t`. -/
def shiftOf (e : n → ℝ) (B : Matrix n n ℂ) (i k : n) : ℂ := if e i * e k < 0 then -B i k / ((|e i| + |e k| : ℝ) : ℂ) else 0

theorem shift_lim (he : ∀ i, e i ≠ 0) (h : ∀ t, Low (at_ e B t) (G t)) (i k : n) : Tendsto (fun t : ℝ => (G t i k - full e i k) / t) (𝓝[≠] 0) (𝓝 (shiftOf e B i k)) := by
  have hlin : ∀ j, Tendsto (fun t => |t| * (stray e (G t) j / t ^ 2)) (𝓝[≠] 0) (𝓝 0) := fun j => by
    have h1 : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); simpa using this
    simpa using h1.mul (stray_two he h j)
  have habs : ∀ t : ℝ, t ≠ 0 → ∀ x : ℝ, |t| * (x / t ^ 2) = x / |t| := fun t ht x => by
    rw [← sq_abs t]; have := abs_ne_zero.2 ht; field_simp
  by_cases hik : i = k
  · subst hik
    have h0 : ¬ e i * e i < 0 := not_lt.2 (mul_self_nonneg _)
    rw [shiftOf, if_neg h0]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ((hlin i).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn := stray_nonneg (e := e) (h t).herm (h t).idem i
    rw [habs t ht, norm_div, Complex.norm_real, Real.norm_eq_abs, diag_stray (h t).herm (h t).idem i]
    split_ifs <;> simp [abs_of_nonneg hn]
  · have hf : full e i k = 0 := by rw [full, if_neg hik]
    simp only [hf, sub_zero]
    by_cases ho : e i * e k < 0
    · rw [shiftOf, if_pos ho]; exact cross_lim he h ho
    · rw [shiftOf, if_neg ho]
      have h1 : Tendsto (fun t => (|t| * (stray e (G t) i / t ^ 2) + |t| * (stray e (G t) k / t ^ 2)) / 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((hlin i).add (hlin k)).div_const 2
      refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h1)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hi := stray_nonneg (e := e) (h t).herm (h t).idem i
      have hk := stray_nonneg (e := e) (h t).herm (h t).idem k
      have h2 := stray_cs (e := e) (h t).herm (h t).idem hik (same_side he ho)
      have h3 : ‖G t i k‖ ≤ (stray e (G t) i + stray e (G t) k) / 2 := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        nlinarith [sq_nonneg (stray e (G t) i - stray e (G t) k)]
      rw [habs t ht, habs t ht, norm_div, Complex.norm_real, Real.norm_eq_abs, ← add_div, div_right_comm]
      exact div_le_div_of_nonneg_right h3 (abs_nonneg t)

/-- The sum over the pairs, a full state with an empty one, each once. -/
def pairSum (e : n → ℝ) (B : Matrix n n ℂ) : ℝ := 1 / 2 * ∑ i, ∑ k ∈ across e i, ‖B i k‖ ^ 2 / (|e i| + |e k|)

theorem energy_split {t : ℝ} {X : Matrix n n ℂ} (h : X.IsHermitian) (h2 : X * X = X) :
    ((at_ e B t * X).trace).re = ∑ i, min (e i) 0 + ∑ i, |e i| * stray e X i + t * ∑ i, ∑ k, (B i k * X k i).re := by
  rw [trace, Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, at_mul, Matrix.mul_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  unfold stray
  rcases lt_or_ge (e i) 0 with hi | hi
  · rw [if_pos hi, min_eq_left hi.le, abs_of_neg hi]; ring
  · rw [if_neg (not_lt.2 hi), min_eq_right hi, abs_of_nonneg hi]; ring

theorem rest_energy (he : ∀ i, e i ≠ 0) {X : Matrix n n ℂ} (h : Low (at_ e B 0) X) : ((at_ e B 0 * X).trace).re = ∑ i, min (e i) 0 := by
  rw [energy_split h.herm h.idem, zero_mul, add_zero, add_eq_left]
  refine sum_eq_zero fun i _ => ?_
  have h1 := stray_small h he i
  rw [abs_zero, zero_mul] at h1
  exact le_antisymm h1 (mul_nonneg (abs_nonneg _) (stray_nonneg h.herm h.idem i))

/-- **The energy to second order**, in the states of the matrix without the field. -/
theorem core_second (hB : B.IsHermitian) (he : ∀ i, e i ≠ 0) (h : ∀ t, Low (at_ e B t) (G t)) :
    Tendsto (fun t : ℝ => (((at_ e B t * G t).trace).re - ∑ i, min (e i) 0 - t * ∑ i, (if e i < 0 then (B i i).re else 0)) / t ^ 2) (𝓝[≠] 0) (𝓝 (-pairSum e B)) := by
  have h1 : Tendsto (fun t : ℝ => ∑ i, |e i| * (stray e (G t) i / t ^ 2)) (𝓝[≠] 0) (𝓝 (∑ i, |e i| * pull e B i)) :=
    tendsto_finset_sum _ fun i _ => (stray_two he h i).const_mul _
  have h2 : Tendsto (fun t : ℝ => ∑ i, ∑ k, (B i k * ((G t k i - full e k i) / t)).re) (𝓝[≠] 0) (𝓝 (∑ i, ∑ k, (B i k * shiftOf e B k i).re)) :=
    tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun k _ => (Complex.continuous_re.tendsto _).comp ((shift_lim he h k i).const_mul _)
  have hval : ∑ i, |e i| * pull e B i + ∑ i, ∑ k, (B i k * shiftOf e B k i).re = -pairSum e B := by
    let w : n → n → ℝ := fun i k => if e i * e k < 0 then ‖B i k‖ ^ 2 / (|e i| + |e k|) ^ 2 else 0
    have hw : ∀ i k, w i k = w k i := fun i k => by simp only [w]; rw [mul_comm (e i), add_comm |e i|, herm_norm hB i k]
    have hne : ∀ i k, |e i| + |e k| ≠ 0 := fun i k => by have := abs_pos.2 (he i); positivity
    have a1 : ∑ i, |e i| * pull e B i = ∑ i, ∑ k, |e i| * w i k := by
      refine sum_congr rfl fun i _ => ?_
      rw [pull, across, sum_filter, mul_sum]
    have a2 : ∑ i, ∑ k, (B i k * shiftOf e B k i).re = ∑ i, ∑ k, -((|e i| + |e k|) * w i k) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      rw [shiftOf, mul_comm (e k)]
      simp only [w]
      split_ifs with ho
      · have h3 : B i k * B k i = ((‖B i k‖ ^ 2 : ℝ) : ℂ) := by
          rw [← hB.apply k i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h4 : B i k * (-B k i / ((|e k| + |e i| : ℝ) : ℂ)) = ((-(‖B i k‖ ^ 2 / (|e k| + |e i|)) : ℝ) : ℂ) := by
          rw [neg_div, mul_neg, ← mul_div_assoc, h3]; push_cast; ring
        rw [h4, Complex.ofReal_re, add_comm |e k|]
        have := hne i k; field_simp
      · simp
    have a3 : ∑ i, ∑ k, |e i| * w i k = 1 / 2 * ∑ i, ∑ k, (|e i| + |e k|) * w i k := by
      have h5 : ∑ i, ∑ k, |e k| * w i k = ∑ i, ∑ k, |e i| * w i k := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by rw [hw]
      simp only [add_mul, sum_add_distrib]
      rw [h5]; ring
    have a4 : pairSum e B = 1 / 2 * ∑ i, ∑ k, (|e i| + |e k|) * w i k := by
      rw [pairSum]; congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [across, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      simp only [w]; split_ifs
      · have := hne i k; field_simp
      · simp
    rw [a1, a2, a3, a4]; simp only [sum_neg_distrib]; ring
  have h6 := h1.add h2
  rw [hval] at h6
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [energy_split (h t).herm (h t).idem]
  have b1 : ∑ i, |e i| * (stray e (G t) i / t ^ 2) = (∑ i, |e i| * stray e (G t) i) / t ^ 2 := by rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  have b2 : ∑ i, ∑ k, (B i k * ((G t k i - full e k i) / t)).re = (∑ i, ∑ k, (B i k * G t k i).re - ∑ i, (if e i < 0 then (B i i).re else 0)) / t := by
    rw [sub_div, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have b3 : (if e i < 0 then (B i i).re else 0) = ∑ k, (B i k * full e k i).re := by
      rw [← Complex.re_sum, mul_full]; split_ifs <;> simp
    rw [b3, sum_div, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have b4 : B i k * ((G t k i - full e k i) / t) = ((1 / t : ℝ) : ℂ) * (B i k * G t k i - B i k * full e k i) := by push_cast; ring
    rw [b4, Complex.re_ofReal_mul, Complex.sub_re]; ring
  rw [b1, b2]
  field_simp
  ring

/-- **The whole sea in a weak field**, for any matrix `W diag(e) W* + tB`: its energy is that of the full states, the first order, and `−t²` times the sum over the pairs of a full and an empty state. -/
theorem second_order (W : unitaryGroup n ℂ) (hB : B.IsHermitian) (he : ∀ i, e i ≠ 0)
    (hH : ∀ t : ℝ, ((W : Matrix n n ℂ) * diagonal (fun i => (e i : ℂ)) * star (W : Matrix n n ℂ) + (t : ℂ) • B).IsHermitian) :
    Tendsto (fun t : ℝ => (seaEnergy (hH t) - seaEnergy (hH 0) - t * ∑ i, (if e i < 0 then ((star (W : Matrix n n ℂ) * B * (W : Matrix n n ℂ)) i i).re else 0)) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (-pairSum e (star (W : Matrix n n ℂ) * B * (W : Matrix n n ℂ)))) := by
  set B' := star (W : Matrix n n ℂ) * B * (W : Matrix n n ℂ) with hB'
  have hW : star (W : Matrix n n ℂ) * (W : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self W
  have hW2 : (W : Matrix n n ℂ) * star (W : Matrix n n ℂ) = 1 := mem_unitaryGroup_iff.1 W.2
  have hB2 : B'.IsHermitian := by rw [hB', star_eq_conjTranspose]; exact isHermitian_conjTranspose_mul_mul _ hB
  let H : ℝ → Matrix n n ℂ := fun t => (W : Matrix n n ℂ) * diagonal (fun i => (e i : ℂ)) * star (W : Matrix n n ℂ) + (t : ℂ) • B
  let G : ℝ → Matrix n n ℂ := fun t => star (W : Matrix n n ℂ) * low (hH t) * (W : Matrix n n ℂ)
  have hHt : ∀ t, star (W : Matrix n n ℂ) * H t * (W : Matrix n n ℂ) = at_ e B' t := fun t => by
    simp only [H, at_, hB', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc _ = (star (W : Matrix n n ℂ) * (W : Matrix n n ℂ)) * diagonal (fun i => (e i : ℂ)) * (star (W : Matrix n n ℂ) * (W : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.one_mul, Matrix.mul_one]
  have hprod : ∀ X Y : Matrix n n ℂ, (star (W : Matrix n n ℂ) * X * (W : Matrix n n ℂ)) * (star (W : Matrix n n ℂ) * Y * (W : Matrix n n ℂ)) = star (W : Matrix n n ℂ) * (X * Y) * (W : Matrix n n ℂ) := fun X Y => by
    calc _ = star (W : Matrix n n ℂ) * X * ((W : Matrix n n ℂ) * star (W : Matrix n n ℂ)) * Y * (W : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hlow : ∀ t, Low (at_ e B' t) (G t) := fun t => by
    obtain ⟨⟨a, b, c, d, f⟩, -⟩ := low_is (hH t)
    rw [← hHt]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact isHermitian_conjTranspose_mul_mul (W : Matrix n n ℂ) a
    · simp only [G]; rw [hprod, b]
    · simp only [G]; rw [hprod, hprod]; exact congrArg (fun X => star (W : Matrix n n ℂ) * X * (W : Matrix n n ℂ)) c
    · simp only [G]; rw [hprod]
      have := d.conjTranspose_mul_mul_same (W : Matrix n n ℂ)
      rw [Matrix.mul_neg, Matrix.neg_mul] at this; exact this
    · have h1 : (1 : Matrix n n ℂ) - G t = star (W : Matrix n n ℂ) * (1 - low (hH t)) * (W : Matrix n n ℂ) := by
        simp only [G]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hW]
      rw [h1, hprod]; exact f.conjTranspose_mul_mul_same (W : Matrix n n ℂ)
  have hE : ∀ t, seaEnergy (hH t) = ((at_ e B' t * G t).trace).re := fun t => by
    have h1 : ∀ X : Matrix n n ℂ, (star (W : Matrix n n ℂ) * X * (W : Matrix n n ℂ)).trace = X.trace := fun X => by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
    rw [← (low_is (hH t)).2, ← hHt]
    simp only [G]
    rw [hprod, h1]
  have h0 : seaEnergy (hH 0) = ∑ i, min (e i) 0 := by rw [hE 0]; exact rest_energy he (hlow 0)
  rw [h0]
  simp only [hE]
  exact core_second hB2 he hlow

end Limit

end RH.SpinSlip

end
