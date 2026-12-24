import Mathlib

/-!
# Real-rooted complex polynomials: Laguerre's step, the operator `S(D)`, limits, Jensen polynomials

`WRR p`: the complex polynomial `p` vanishes at no non-real point unless `p = 0`.

* `WRR.derivative_sub` (Laguerre): `p' − r p` is again `WRR` for real `r`; the proof reads the imaginary part of the
  logarithmic derivative `p'/p = ∑ 1/(z − a)` at a non-real `z`.
* `WRR.diffOp`: for `S` real-rooted, `S(D) = lc · ∏ (D − a)` preserves `WRR`.
* `WRR.monoIm`, `MonoIm.wrr`: `WRR p` iff `|p(x + i t)|` is monotone in `|t|`; the second form passes to pointwise limits
  (`MonoIm.of_tendsto`), which replaces Hurwitz's theorem for polynomials.
* **`jensen_wrr_of_approx`** (Jensen–Pólya): if `R_N` are real-rooted and `k! · [x^k] R_N → α k` for every `k`, then
  for every `d, n` the reversed Jensen polynomial `∑_{i ≤ d} C(d,i) α(n+i) X^{d−i}` is real-rooted or zero; it is
  `(R_N^{(n)})(D) X^d` in the limit.
* **`jensen_ne_zero_of_approx`**: the Jensen polynomial `∑_{j ≤ d} C(d,j) α(n+j) w^j` has no non-real zero when
  `α(n+d) ≠ 0`.
-/

namespace RH.JensenHyperbolic

open Polynomial Complex Filter Topology

/-- `p` vanishes at no non-real point unless `p = 0` (a real-rooted polynomial, or zero). -/
def WRR (p : ℂ[X]) : Prop := ∀ z : ℂ, z.im ≠ 0 → p.eval z = 0 → p = 0

theorem WRR.zero : WRR 0 := fun _ _ _ => rfl

/-- `p = lc · ∏ (X − a)` over its roots. -/
theorem prod_roots (p : ℂ[X]) :
    C p.leadingCoeff * (p.roots.map (fun a => X - C a)).prod = p :=
  C_leadingCoeff_mul_prod_multiset_X_sub_C (splits_iff_card_roots.mp (IsAlgClosed.splits p))

theorem eval_prod_roots (p : ℂ[X]) (z : ℂ) :
    p.eval z = p.leadingCoeff * (p.roots.map (fun a => z - a)).prod := by
  conv_lhs => rw [← prod_roots p]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro a _
  simp

theorem WRR.im_root {p : ℂ[X]} (hp : WRR p) (hp0 : p ≠ 0) {a : ℂ} (ha : a ∈ p.roots) :
    a.im = 0 := by
  by_contra h
  exact hp0 (hp a h ((mem_roots hp0).mp ha))

/-- The logarithmic derivative: `p'(z) = p(z) ∑_a 1/(z − a)` at a point where `p(z) ≠ 0`. -/
theorem eval_derivative_eq (p : ℂ[X]) {z : ℂ} (hz : p.eval z ≠ 0) :
    (derivative p).eval z = p.eval z * (p.roots.map (fun a => (z - a)⁻¹)).sum := by
  classical
  have hP : (p.roots.map (fun a => z - a)).prod ≠ 0 := by
    intro h; apply hz; rw [eval_prod_roots, h, mul_zero]
  have hd : (derivative p).eval z = p.leadingCoeff *
      (p.roots.map (fun a => ((p.roots.erase a).map (fun b => z - b)).prod)).sum := by
    conv_lhs => rw [← prod_roots p]
    rw [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C, derivative_prod,
      eval_multisetSum, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro a _
    simp [eval_multiset_prod, Multiset.map_map]
  rw [hd, eval_prod_roots, mul_assoc]
  congr 1
  rw [← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  have h := Multiset.prod_map_erase (f := fun b => z - b) ha
  have hza : z - a ≠ 0 := by
    intro h0; apply hP; rw [← h, h0, zero_mul]
  rw [← h]
  field_simp

theorem im_multiset_sum (s : Multiset ℂ) : s.sum.im = (s.map Complex.im).sum :=
  Multiset.induction_on s (by simp) (fun a s ih => by simp [ih])

theorem multiset_sum_pos {s : Multiset ℝ} (h : ∀ x ∈ s, 0 < x) (hs : s ≠ 0) : 0 < s.sum := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.sum_cons]
  have h1 := h a (Multiset.mem_cons_self a t)
  have h2 : 0 ≤ t.sum := Multiset.sum_nonneg (fun x hx => (h x (Multiset.mem_cons_of_mem hx)).le)
  linarith

/-- **Laguerre's step**: if `p` is real-rooted (or zero) and `r` is real, so is `p' − r p`. -/
theorem WRR.derivative_sub {p : ℂ[X]} (hp : WRR p) {r : ℂ} (hr : r.im = 0) :
    WRR (derivative p - C r * p) := by
  intro z hz hq
  by_cases hp0 : p = 0
  · simp [hp0]
  have hpz : p.eval z ≠ 0 := fun h => hp0 (hp z hz h)
  by_cases hs : p.roots = 0
  · have hpc : p = C p.leadingCoeff := by
      have := prod_roots p
      rw [hs] at this
      simpa using this.symm
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, hpc⟩
    rw [eval_sub, derivative_C, eval_zero, eval_mul, eval_C, eval_C, zero_sub, neg_eq_zero] at hq
    rw [derivative_C, zero_sub, neg_eq_zero, ← C_mul, C_eq_zero]
    exact hq
  · exfalso
    rw [eval_sub, eval_mul, eval_C, eval_derivative_eq p hpz] at hq
    have hsum : (p.roots.map (fun a => (z - a)⁻¹)).sum = r := by
      have h1 : p.eval z * ((p.roots.map (fun a => (z - a)⁻¹)).sum - r) = 0 := by
        rw [mul_sub]; linear_combination hq
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hpz)
    have him : z.im * (p.roots.map (fun a => (z - a)⁻¹)).sum.im =
        -(p.roots.map (fun a => z.im ^ 2 / normSq (z - a))).sum := by
      rw [im_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_neg]
      congr 1
      apply Multiset.map_congr rfl
      intro a ha
      have ha0 : a.im = 0 := hp.im_root hp0 ha
      simp only [Function.comp_apply, Complex.inv_im, Complex.sub_im, ha0, sub_zero]
      ring
    have hpos : 0 < (p.roots.map (fun a => z.im ^ 2 / normSq (z - a))).sum := by
      apply multiset_sum_pos _ (by simpa using hs)
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      have hne : z - a ≠ 0 := by
        intro h0
        apply hz
        have := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.zero_im, hp.im_root hp0 ha, sub_zero] at this
        exact this
      exact div_pos (by positivity) (Complex.normSq_pos.mpr hne)
    rw [hsum, hr, mul_zero] at him
    linarith

theorem WRR.derivative_wrr {p : ℂ[X]} (hp : WRR p) : WRR (derivative p) := by
  simpa using hp.derivative_sub (r := 0) (by simp)

theorem WRR.iterate_derivative {p : ℂ[X]} (hp : WRR p) (n : ℕ) : WRR (derivative^[n] p) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.derivative_wrr

theorem WRR.smul {p : ℂ[X]} (hp : WRR p) (c : ℂ) : WRR (c • p) := by
  intro z hz h
  rw [eval_smul, smul_eq_mul, mul_eq_zero] at h
  rcases h with h | h
  · simp [h]
  · simp [hp z hz h]

theorem wrr_X_pow (d : ℕ) : WRR (X ^ d) := by
  intro z hz h
  exfalso
  rw [eval_pow, eval_X] at h
  have hz0 : z = 0 := by
    by_contra hne
    exact pow_ne_zero d hne h
  exact hz (by simp [hz0])

/-! ## The operator `S(D)` -/

/-- The derivative as a linear endomorphism of `ℂ[X]`. -/
noncomputable def D : Module.End ℂ ℂ[X] := Polynomial.derivative

/-- `S(D) = ∑ S_k D^k`, the polynomial `S` evaluated at the derivative. -/
noncomputable def diffOp (S : ℂ[X]) : Module.End ℂ ℂ[X] := aeval D S

theorem diffOp_X_sub_C (a : ℂ) (q : ℂ[X]) : diffOp (X - C a) q = derivative q - C a * q := by
  simp [diffOp, D, Module.algebraMap_end_apply, smul_eq_C_mul]

theorem WRR.diffOp_prod (s : Multiset ℂ) (hs : ∀ a ∈ s, a.im = 0) {p : ℂ[X]} (hp : WRR p) :
    WRR (diffOp (s.map (fun a => X - C a)).prod p) := by
  induction s using Multiset.induction_on with
  | empty => simpa [diffOp] using hp
  | cons a s ih =>
    have e : diffOp ((X - C a) * (s.map (fun a => X - C a)).prod) p =
        diffOp (X - C a) (diffOp (s.map (fun a => X - C a)).prod p) := by
      simp only [diffOp, map_mul, Module.End.mul_apply]
    rw [Multiset.map_cons, Multiset.prod_cons, e, diffOp_X_sub_C]
    exact (ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))).derivative_sub
      (hs a (Multiset.mem_cons_self a s))

/-- `S(D)` preserves real-rootedness when `S` is real-rooted. -/
theorem WRR.diffOp {S p : ℂ[X]} (hS : WRR S) (hp : WRR p) : WRR (diffOp S p) := by
  by_cases hS0 : S = 0
  · rw [hS0]
    simpa [RH.JensenHyperbolic.diffOp] using WRR.zero
  · have e : RH.JensenHyperbolic.diffOp S p =
        S.leadingCoeff • RH.JensenHyperbolic.diffOp (S.roots.map (fun a => X - C a)).prod p := by
      conv_lhs => rw [← prod_roots S]
      simp only [RH.JensenHyperbolic.diffOp, map_mul, aeval_C, Module.End.mul_apply,
        Module.algebraMap_end_apply]
    rw [e]
    exact (WRR.diffOp_prod _ (fun a ha => hS.im_root hS0 ha) hp).smul _

/-- `S(D) X^d` evaluated at `w`: `∑_{i ≤ d} S_i · d!/(d−i)! · w^{d−i}`. -/
theorem eval_diffOp_X_pow (S : ℂ[X]) (d : ℕ) (w : ℂ) :
    (diffOp S (X ^ d)).eval w =
      ∑ i ∈ Finset.range (d + 1), S.coeff i * (d.descFactorial i : ℂ) * w ^ (d - i) := by
  have hlt : S.natDegree < S.natDegree + d + 1 := by omega
  rw [diffOp, aeval_eq_sum_range' hlt, LinearMap.sum_apply, eval_finsetSum]
  have hterm : ∀ i, eval w ((S.coeff i • D ^ i) (X ^ d)) =
      S.coeff i * (d.descFactorial i : ℂ) * w ^ (d - i) := by
    intro i
    rw [LinearMap.smul_apply, Module.End.pow_apply, D, iterate_derivative_X_pow_eq_smul, eval_smul,
      eval_smul, eval_pow, eval_X]
    simp only [smul_eq_mul]
    ring
  simp_rw [hterm]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

/-! ## Monotone modulus off the real axis, and limits -/

/-- `|p(x + i t)|` is monotone in `|t|`. -/
def MonoIm (p : ℂ[X]) : Prop :=
  ∀ x t y : ℝ, |t| ≤ |y| → ‖p.eval (x + t * I)‖ ≤ ‖p.eval (x + y * I)‖

theorem norm_sub_le_of_im (a : ℂ) (ha : a.im = 0) (x t y : ℝ) (h : |t| ≤ |y|) :
    ‖(x + t * I) - a‖ ≤ ‖(x + y * I) - a‖ := by
  have h2 : t ^ 2 ≤ y ^ 2 := sq_le_sq.mpr h
  rw [← Real.sqrt_sq (norm_nonneg ((x + t * I) - a)), ← Real.sqrt_sq (norm_nonneg ((x + y * I) - a)),
    Complex.sq_norm, Complex.sq_norm]
  apply Real.sqrt_le_sqrt
  simp [Complex.normSq_apply, ha]
  nlinarith

theorem norm_multiset_prod_map (s : Multiset ℂ) (f : ℂ → ℂ) :
    ‖(s.map f).prod‖ = (s.map (fun a => ‖f a‖)).prod :=
  Multiset.induction_on s (by simp) (fun a s ih => by simp [ih])

theorem WRR.monoIm {p : ℂ[X]} (hp : WRR p) : MonoIm p := by
  intro x t y h
  by_cases hp0 : p = 0
  · simp [hp0]
  rw [eval_prod_roots, eval_prod_roots, norm_mul, norm_mul, norm_multiset_prod_map,
    norm_multiset_prod_map]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Multiset.prod_map_le_prod_map₀
  · intros; exact norm_nonneg _
  · intro a ha
    exact norm_sub_le_of_im a (hp.im_root hp0 ha) x t y h

theorem MonoIm.wrr {p : ℂ[X]} (hp : MonoIm p) : WRR p := by
  intro z hz hpz
  apply eq_zero_of_infinite_isRoot
  have hy : (0 : ℝ) < |z.im| := abs_pos.mpr hz
  have hsub : (fun t : ℝ => (z.re : ℂ) + t * I) '' Set.Icc 0 |z.im| ⊆ {w | p.IsRoot w} := by
    rintro _ ⟨t, ht, rfl⟩
    have := hp z.re t z.im (by rw [abs_of_nonneg ht.1]; exact ht.2)
    rw [Complex.re_add_im, hpz, norm_zero] at this
    exact norm_le_zero_iff.mp this
  refine Set.Infinite.mono hsub (Set.Infinite.image ?_ (Set.Icc_infinite hy))
  intro a _ b _ hab
  simpa using congrArg Complex.im hab

theorem MonoIm.of_tendsto {T : ℕ → ℂ[X]} {p : ℂ[X]} (hT : ∀ N, MonoIm (T N))
    (h : ∀ w, Tendsto (fun N => (T N).eval w) atTop (𝓝 (p.eval w))) : MonoIm p := by
  intro x t y hty
  exact le_of_tendsto_of_tendsto' (h _).norm (h _).norm (fun N => hT N x t y hty)

/-- Real-rootedness passes to pointwise limits of polynomials. -/
theorem WRR.of_tendsto {T : ℕ → ℂ[X]} {p : ℂ[X]} (hT : ∀ N, WRR (T N))
    (h : ∀ w, Tendsto (fun N => (T N).eval w) atTop (𝓝 (p.eval w))) : WRR p :=
  (MonoIm.of_tendsto (fun N => (hT N).monoIm) h).wrr

/-! ## Jensen polynomials of a limit of real-rooted polynomials -/

/-- **Jensen–Pólya.** If `R_N` are real-rooted and `k! · [x^k] R_N → α k` for every `k`, then the reversed Jensen
polynomial `∑_{i ≤ d} C(d,i) α(n+i) X^{d−i}` is real-rooted or zero: it is the limit of `(R_N^{(n)})(D) X^d`. -/
theorem jensen_wrr_of_approx (R : ℕ → ℂ[X]) (hR : ∀ N, WRR (R N)) (α : ℕ → ℂ)
    (hα : ∀ k, Tendsto (fun N => (k.factorial : ℂ) * (R N).coeff k) atTop (𝓝 (α k))) (d n : ℕ) :
    WRR (∑ i ∈ Finset.range (d + 1), C ((d.choose i : ℂ) * α (n + i)) * X ^ (d - i)) := by
  apply WRR.of_tendsto (T := fun N => diffOp (derivative^[n] (R N)) (X ^ d))
    (fun N => WRR.diffOp (WRR.iterate_derivative (hR N) n) (wrr_X_pow d))
  intro w
  simp only [eval_diffOp_X_pow, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply tendsto_finsetSum
  intro i _
  have hc : ∀ N, (derivative^[n] (R N)).coeff i * (d.descFactorial i : ℂ) * w ^ (d - i) =
      ((i + n).factorial : ℂ) * (R N).coeff (i + n) * ((d.choose i : ℂ) * w ^ (d - i)) := by
    intro N
    rw [coeff_iterate_derivative, nsmul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose d i]
    have hf := Nat.factorial_mul_descFactorial (show n ≤ i + n by omega)
    rw [Nat.add_sub_cancel] at hf
    rw [← hf]
    push_cast
    ring
  simp_rw [hc]
  have hlim := (hα (i + n)).mul_const ((d.choose i : ℂ) * w ^ (d - i))
  rw [show (d.choose i : ℂ) * α (n + i) * w ^ (d - i) = α (i + n) * ((d.choose i : ℂ) * w ^ (d - i)) by
    rw [Nat.add_comm n i]; ring]
  exact hlim

theorem sum_eq_pow_mul_sum_inv (c : ℕ → ℂ) (d : ℕ) {w : ℂ} (hw : w ≠ 0) :
    ∑ i ∈ Finset.range (d + 1), c i * w ^ i =
      w ^ d * ∑ i ∈ Finset.range (d + 1), c i * w⁻¹ ^ (d - i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ d := by simp only [Finset.mem_range] at hi; omega
  have e : w ^ d = w ^ i * w ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hid]
  rw [e, inv_pow]
  field_simp

/-- A polynomial whose reversal is real-rooted and whose top coefficient `c d` is nonzero has no non-real zero. -/
theorem sum_ne_zero_of_rev (c : ℕ → ℂ) (d : ℕ)
    (hrev : WRR (∑ i ∈ Finset.range (d + 1), C (c i) * X ^ (d - i))) (hc : c d ≠ 0) {w : ℂ}
    (hw : w.im ≠ 0) : ∑ i ∈ Finset.range (d + 1), c i * w ^ i ≠ 0 := by
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (by simp)
  intro h
  rw [sum_eq_pow_mul_sum_inv c d hw0, mul_eq_zero] at h
  rcases h with h | h
  · exact (pow_ne_zero d hw0 h).elim
  have hinv : (w⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hw) (Complex.normSq_pos.mpr hw0).ne'
  have hev : (∑ i ∈ Finset.range (d + 1), C (c i) * X ^ (d - i)).eval w⁻¹ = 0 := by
    simpa [eval_finsetSum] using h
  have h0 := hrev _ hinv hev
  have h00 := congrArg (eval 0) h0
  rw [eval_finsetSum, eval_zero, Finset.sum_eq_single d] at h00
  · simp at h00
    exact hc h00
  · intro i hi hid
    simp only [Finset.mem_range] at hi
    rw [eval_mul, eval_C, eval_pow, eval_X, zero_pow (by omega), mul_zero]
  · intro hd; simp at hd

/-- **The Jensen polynomials of a limit of real-rooted polynomials have no non-real zero**: with `R_N` real-rooted,
`k! · [x^k] R_N → α k`, and `α(n+d) ≠ 0`, the polynomial `∑_{j ≤ d} C(d,j) α(n+j) w^j` vanishes at no non-real `w`. -/
theorem jensen_ne_zero_of_approx (R : ℕ → ℂ[X]) (hR : ∀ N, WRR (R N)) (α : ℕ → ℂ)
    (hα : ∀ k, Tendsto (fun N => (k.factorial : ℂ) * (R N).coeff k) atTop (𝓝 (α k))) (d n : ℕ)
    (hα0 : α (n + d) ≠ 0) {w : ℂ} (hw : w.im ≠ 0) :
    ∑ j ∈ Finset.range (d + 1), (d.choose j : ℂ) * α (n + j) * w ^ j ≠ 0 :=
  sum_ne_zero_of_rev (fun j => (d.choose j : ℂ) * α (n + j)) d (jensen_wrr_of_approx R hR α hα d n)
    (by simpa using hα0) hw

end RH.JensenHyperbolic
