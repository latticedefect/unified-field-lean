import Vendor.Whole.Dec25.NumberFieldAbc.ArchNF
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Cheap replacements over `𝓞 F`

Step 6 of the number-field form of OpenAI's `build` (`NOTES.md`): OpenAI's `replace_label`
(`Effective/Rational/Replacement.lean`) for `frameForm`, at an auxiliary prime `p`.

Over `ℚ` the entries are coprime and OpenAI lifts the target modulo `p^s`, finds `a, b` with
`a A₀ + b A₁ ≡ 1 (mod p^s)`, and scales the digits of the exponent-one factors by
`uᵢ = S − vᵢ Δ ≡ 1 (mod p^s)` (`S = a A₀ + b A₁`, `Δ = A₀ + A₁ − A₂`, `v = (a, b, 0)`), so that
`u₀A₀ + u₁A₁ = u₂A₂`. Over `F` the entries have a gcd ideal `𝔡′` (not `1` in general; `TripleNF.lean`), and `p` can
divide `N 𝔡′`. **The plan fix:** with `N ∈ (α₀, α₁)` a nonzero integer and `v = v_p(N)`, lift modulo `p^{s+v}`;
integer Bézout gives `S ≡ p^v (mod p^{s+v})`, and the multipliers `uᵢ = (S − vᵢ Δ)/p^v` are integers of `F` with
`uᵢ ≡ 1 (mod p^s)`. Multiplication by `u = μ₀ + μ₁ ω` acts on the two digit strings of a factor by the integer matrix
of `u` in the frame (`ω² = t ω − n`).

* `exists_lift`: positive lifts modulo `M`.
* `Frame.exists_red`: reduction of an integer of `F` modulo `M` with `w ≤ M (1 + C)`.
* `exists_bezout_mod`: `a′ α₀ + b′ α₁ = p^v + p^{s+v} q`.
* `scalePt`, `val_scalePt`: the scaled point and its entries `uᵢ Aᵢ`.
* `place_val_le`: the entries at a point with `|yⱼ| ≤ B` have `w ≤ exp(c k) B^k`.
* **`exists_replacement`**: a label `y′ ≡ z (mod p^s)` with `|y′ⱼ| ≤ 32 C³ M^{K+2} exp(c K)`,
  `M = p^{s + v_p(N)}`.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField NumberField.InfinitePlace Module Ideal MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace RH.NumberFieldAbc

variable {F : Type} [Field F] [NumberField F]

/-! ## Lifts and reductions -/

/-- Positive lifts modulo `M` (as OpenAI's private `lift_pos`). -/
theorem exists_lift {σ : Type} (M : ℕ) (hM : 0 < M) (z : σ → ℤ) :
    ∃ y : σ → ℤ, (∀ j, 1 ≤ y j ∧ y j ≤ M) ∧ ∀ j, (M : ℤ) ∣ y j - z j := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨fun j => (z j - 1) % M + 1, fun j => ⟨?_, ?_⟩, fun j => ?_⟩
  · show 1 ≤ (z j - 1) % M + 1
    have := Int.emod_nonneg (z j - 1) hM'.ne'; omega
  · show (z j - 1) % M + 1 ≤ M
    have := Int.emod_lt_of_pos (z j - 1) hM'; omega
  · refine ⟨-((z j - 1) / M), ?_⟩
    have h := Int.emod_def (z j - 1) M
    show (z j - 1) % M + 1 - z j = M * -((z j - 1) / M)
    linear_combination h

/-- **Reduction modulo `M`** in the frame: `e ≡ e′ (mod M)` with `w(e′) ≤ M (1 + C)`. -/
theorem Frame.exists_red (fr : Frame F) (M : ℕ) (hM : 0 < M) (e : 𝓞 F) :
    ∃ e' : 𝓞 F, (M : 𝓞 F) ∣ e - e' ∧ ∀ w : InfinitePlace F, w (e' : F) ≤ M * (1 + fr.C) := by
  obtain ⟨P, Q, hPQ, -⟩ := fr.coord e
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨((P % M : ℤ) : 𝓞 F) + ((Q % M : ℤ) : 𝓞 F) * fr.ω, ⟨((P / M : ℤ) : 𝓞 F) + ((Q / M : ℤ) : 𝓞 F) * fr.ω, ?_⟩,
    fun w => ?_⟩
  · rw [hPQ]
    have h1 := Int.emod_def P M
    have h2 := Int.emod_def Q M
    rw [h1, h2]
    push_cast; ring
  · rw [place_eq_norm, map_add, map_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, ψ_intCast, ψ_intCast, ← place_eq_norm]
    have hP0 := Int.emod_nonneg P hM'.ne'
    have hP1 := Int.emod_lt_of_pos P hM'
    have hQ0 := Int.emod_nonneg Q hM'.ne'
    have hQ1 := Int.emod_lt_of_pos Q hM'
    have e1 : |((P % M : ℤ) : ℝ)| ≤ M := by
      rw [abs_of_nonneg (by exact_mod_cast hP0)]; exact_mod_cast hP1.le
    have e2 : |((Q % M : ℤ) : ℝ)| ≤ M := by
      rw [abs_of_nonneg (by exact_mod_cast hQ0)]; exact_mod_cast hQ1.le
    have hω := fr.ω_le w
    have hMp : (0 : ℝ) ≤ M := by positivity
    nlinarith [abs_nonneg ((Q % M : ℤ) : ℝ), apply_nonneg w (fr.ω : F)]

/-- **Integer Bézout through the `p`-part of `N`.** -/
theorem exists_bezout_mod {α₀ α₁ : 𝓞 F} {N : ℕ} (hN : N ≠ 0) (hmem : (N : 𝓞 F) ∈ span {α₀, α₁})
    {p : ℕ} (hp : p.Prime) (s : ℕ) :
    ∃ (a' b' : 𝓞 F) (q : ℤ), a' * α₀ + b' * α₁ =
      (p : 𝓞 F) ^ N.factorization p + (p : 𝓞 F) ^ (s + N.factorization p) * q := by
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hmem
  set v := N.factorization p
  set N₁ := ordCompl[p] N
  have hN₁ : Nat.Coprime p N₁ := Nat.coprime_ordCompl hp hN
  have hNe : p ^ v * N₁ = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hcop : IsCoprime ((N₁ : ℕ) : ℤ) ((p : ℤ) ^ s) := by
    have h1 : IsCoprime ((N₁ : ℕ) : ℤ) ((p ^ s : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left s hN₁).symm
    push_cast at h1
    exact h1
  obtain ⟨u₁, u₂, hu⟩ := hcop
  refine ⟨(u₁ : 𝓞 F) * c, (u₁ : 𝓞 F) * d, -u₂, ?_⟩
  have h1 : (u₁ : 𝓞 F) * c * α₀ + (u₁ : 𝓞 F) * d * α₁ = (u₁ : 𝓞 F) * N := by
    rw [← hcd]; ring
  rw [h1, ← hNe]
  have h2 : ((u₁ * N₁ + u₂ * p ^ s : ℤ) : 𝓞 F) = 1 := by rw [hu]; simp
  push_cast at h2 ⊢
  linear_combination (p : 𝓞 F) ^ v * h2

/-! ## The scaled point -/

variable {E k : ℕ}

/-- The point with the digits of the exponent-`x₀` factor of entry `i` multiplied by `μ i = (μ₀, μ₁)` (the
integer matrix of `μ₀ + μ₁ ω` in the frame, `ω² = t ω − n`). -/
def scalePt (x₀ : Fin E) (t n : ℤ) (μ : Fin 3 → ℤ × ℤ) (y : FAxis E k → ℤ) : FAxis E k → ℤ
  | none => y none
  | some (i, x, b, j) =>
    if x = x₀ then
      (if b then (μ i).2 * y (some (i, x, false, j)) + ((μ i).1 + t * (μ i).2) * y (some (i, x, true, j))
       else (μ i).1 * y (some (i, x, false, j)) - n * (μ i).2 * y (some (i, x, true, j)))
    else y (some (i, x, b, j))

theorem eval_fdig_scalePt_ne (c : FCode E k) {x₀ : Fin E} (t n : ℤ) (μ : Fin 3 → ℤ × ℤ)
    (y : FAxis E k → ℤ) (i : Fin 3) {x : Fin E} (hx : x ≠ x₀) (b : Bool) :
    eval (scalePt x₀ t n μ y) (fdig c i x b) = eval y (fdig c i x b) := by
  rw [eval_fdig, eval_fdig]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fcoord, scalePt, if_neg hx]

theorem eval_fdig_scalePt_false (c : FCode E k) (x₀ : Fin E) (t n : ℤ) (μ : Fin 3 → ℤ × ℤ)
    (y : FAxis E k → ℤ) (i : Fin 3) :
    eval (scalePt x₀ t n μ y) (fdig c i x₀ false) =
      (μ i).1 * eval y (fdig c i x₀ false) - n * (μ i).2 * eval y (fdig c i x₀ true) := by
  rw [eval_fdig, eval_fdig, eval_fdig, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fcoord, scalePt, if_pos rfl, Bool.false_eq_true, if_false, ite_true, if_true]
  ring

theorem eval_fdig_scalePt_true (c : FCode E k) (x₀ : Fin E) (t n : ℤ) (μ : Fin 3 → ℤ × ℤ)
    (y : FAxis E k → ℤ) (i : Fin 3) :
    eval (scalePt x₀ t n μ y) (fdig c i x₀ true) =
      (μ i).2 * eval y (fdig c i x₀ false) + ((μ i).1 + t * (μ i).2) * eval y (fdig c i x₀ true) := by
  rw [eval_fdig, eval_fdig, eval_fdig, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fcoord, scalePt, if_pos rfl, if_true, ite_true]
  ring

/-- The factor values at the scaled point. -/
theorem eval_fpoly_scalePt (fr : Frame F) (c : FCode E k) (x₀ : Fin E) (μ : Fin 3 → ℤ × ℤ)
    (y : FAxis E k → ℤ) (i : Fin 3) (x : Fin E) :
    eval (fun j => (scalePt x₀ fr.t fr.n μ y j : 𝓞 F)) (fpoly fr c i x) =
      (if x = x₀ then ((μ i).1 + (μ i).2 * fr.ω : 𝓞 F) else 1) *
        eval (fun j => (y j : 𝓞 F)) (fpoly fr c i x) := by
  rw [eval_fpoly, eval_fpoly]
  split
  · next hx =>
    subst hx
    rw [eval_fdig_scalePt_false, eval_fdig_scalePt_true]
    push_cast
    have hsq := fr.sq
    linear_combination (-(↑(μ i).2 * ↑(eval y (fdig c i x true))) : 𝓞 F) * hsq
  · next hx =>
    rw [eval_fdig_scalePt_ne c _ _ μ y i hx, eval_fdig_scalePt_ne c _ _ μ y i hx, one_mul]

/-- The entries at the scaled point: `val y′ i = (μ₀ + μ₁ ω) · val y i`. -/
theorem val_scalePt (fr : Frame F) (c : FCode E k) (x₀ : Fin E) (hx₀ : x₀.val = 0)
    (μ : Fin 3 → ℤ × ℤ) (y : FAxis E k → ℤ) (i : Fin 3) :
    (frameForm fr c).val (scalePt x₀ fr.t fr.n μ y) i =
      ((μ i).1 + (μ i).2 * fr.ω : 𝓞 F) * (frameForm fr c).val y i := by
  simp only [FormR.val, FormR.a, map_prod, map_pow]
  have h1 : ∀ x, eval (fun j => (scalePt x₀ fr.t fr.n μ y j : 𝓞 F)) ((frameForm fr c).g i x) =
      (if x = x₀ then ((μ i).1 + (μ i).2 * fr.ω : 𝓞 F) else 1) *
        eval (fun j => (y j : 𝓞 F)) ((frameForm fr c).g i x) :=
    fun x => eval_fpoly_scalePt fr c x₀ μ y i x
  simp_rw [h1, mul_pow]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single_of_mem x₀ (Finset.mem_univ _) (fun x _ hx => by rw [if_neg hx, one_pow]),
    if_pos rfl, show powIdx x₀ = 1 by simp [powIdx, hx₀], pow_one]

theorem scalePt_congr (x₀ : Fin E) (t n : ℤ) (μ : Fin 3 → ℤ × ℤ) (y : FAxis E k → ℤ) {m : ℤ}
    (h0 : ∀ i, m ∣ (μ i).1 - 1) (h1 : ∀ i, m ∣ (μ i).2) (j : FAxis E k) :
    m ∣ y j - scalePt x₀ t n μ y j := by
  rcases j with _ | ⟨i, x, b, j⟩
  · simp [scalePt]
  · simp only [scalePt]
    split
    · cases b
      · simp only [Bool.false_eq_true, if_false]
        have e : y (some (i, x, false, j)) - ((μ i).1 * y (some (i, x, false, j)) -
            n * (μ i).2 * y (some (i, x, true, j))) =
            -(((μ i).1 - 1) * y (some (i, x, false, j))) + n * y (some (i, x, true, j)) * (μ i).2 := by ring
        rw [e]
        exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left (h0 i) _)) (dvd_mul_of_dvd_right (h1 i) _)
      · simp only [if_true]
        have e : y (some (i, x, true, j)) - ((μ i).2 * y (some (i, x, false, j)) +
            ((μ i).1 + t * (μ i).2) * y (some (i, x, true, j))) =
            -((μ i).2 * (y (some (i, x, false, j)) + t * y (some (i, x, true, j)))) -
              ((μ i).1 - 1) * y (some (i, x, true, j)) := by ring
        rw [e]
        exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left (h1 i) _)) (dvd_mul_of_dvd_left (h0 i) _)
    · simp

theorem scalePt_le (fr : Frame F) (x₀ : Fin E) (μ : Fin 3 → ℤ × ℤ) (y : FAxis E k → ℤ) {B U : ℝ}
    (hy : ∀ j, |(y j : ℝ)| ≤ B) (hU : ∀ i, |((μ i).1 : ℝ)| + |((μ i).2 : ℝ)| ≤ U) (j : FAxis E k) :
    |(scalePt x₀ fr.t fr.n μ y j : ℝ)| ≤ (1 + fr.C) * (1 + U) * B := by
  have hC := fr.two_le_C
  have hB : 0 ≤ B := (abs_nonneg _).trans (hy j)
  have hU0 : ∀ i, 0 ≤ U := fun i => (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hU i)
  rcases j with _ | ⟨i, x, b, j⟩
  · simp only [scalePt]
    have := hy none
    have : 1 ≤ (1 + fr.C) * (1 + U) := by nlinarith [hU0 0]
    nlinarith
  · simp only [scalePt]
    have hyF := hy (some (i, x, false, j))
    have hyT := hy (some (i, x, true, j))
    have hμ := hU i
    have ht := fr.t_le
    have hn := fr.n_le
    split
    · cases b
      · simp only [Bool.false_eq_true, if_false]
        push_cast
        calc |((μ i).1 : ℝ) * y (some (i, x, false, j)) - fr.n * (μ i).2 * y (some (i, x, true, j))| ≤
            |((μ i).1 : ℝ)| * B + fr.C * |((μ i).2 : ℝ)| * B := by
              refine (abs_sub _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyF (abs_nonneg _)
              · rw [abs_mul, abs_mul]
                exact mul_le_mul (mul_le_mul_of_nonneg_right hn (abs_nonneg _)) hyT (abs_nonneg _)
                  (by positivity)
          _ ≤ (1 + fr.C) * (1 + U) * B := by
              have hC1 : (1 : ℝ) ≤ fr.C := by linarith
              have h1 : |((μ i).1 : ℝ)| * B ≤ fr.C * |((μ i).1 : ℝ)| * B := by
                have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1
                  (abs_nonneg ((μ i).1 : ℝ))) hB
                simpa using h
              have h4 : fr.C * ((|((μ i).1 : ℝ)| + |((μ i).2 : ℝ)|) * B) ≤ fr.C * (U * B) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ hB) (by linarith)
              have h6 : 0 ≤ (1 + U) * B := mul_nonneg (by linarith [hU0 0]) hB
              have h7 : 0 ≤ U * B := mul_nonneg (hU0 0) hB
              nlinarith
      · simp only [if_true]
        push_cast
        calc |((μ i).2 : ℝ) * y (some (i, x, false, j)) + ((μ i).1 + fr.t * (μ i).2) *
              y (some (i, x, true, j))| ≤
            |((μ i).2 : ℝ)| * B + (|((μ i).1 : ℝ)| + fr.C * |((μ i).2 : ℝ)|) * B := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyF (abs_nonneg _)
              · rw [abs_mul]
                refine mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) hyT (abs_nonneg _)
                  (by positivity)
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
          _ ≤ (1 + fr.C) * (1 + U) * B := by
              have h4 : (1 + fr.C) * ((|((μ i).1 : ℝ)| + |((μ i).2 : ℝ)|) * B) ≤ (1 + fr.C) * (U * B) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ hB) (by linarith)
              have h5 : 0 ≤ fr.C * |((μ i).1 : ℝ)| * B :=
                mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) hB
              have h6 : 0 ≤ (1 + fr.C) * B := mul_nonneg (by linarith) hB
              nlinarith
    · have : 1 ≤ (1 + fr.C) * (1 + U) := by nlinarith [hU0 0]
      nlinarith [hy (some (i, x, b, j))]

/-! ## Sizes of the entries -/

/-- The entries at a point with `|yⱼ| ≤ B` (`B ≥ 1`): `w(val y ℓ) ≤ exp(c k_ℓ) B^{k_ℓ}`,
`c = 1 + log(1 + C)`. -/
theorem place_val_le (fr : Frame F) (c : FCode E k) (w : InfinitePlace F) (y : FAxis E k → ℤ) {B : ℝ}
    (hB : 1 ≤ B) (hy : ∀ j, |(y j : ℝ)| ≤ B) (ℓ : Fin 3) :
    w (((frameForm fr c).val y ℓ : 𝓞 F) : F) ≤
      exp ((1 + Real.log (1 + fr.C)) * (frameForm fr c).skel.k ℓ) * B ^ (frameForm fr c).skel.k ℓ := by
  rw [place_eq_norm, FormR.val, ringHom_eval]
  have hx : ∀ j, ‖((ψ w) ∘ fun j => ((y j : ℤ) : 𝓞 F)) j‖ ≤ B := by
    intro j; simp only [Function.comp]; rw [ψ_intCast]; exact hy j
  refine (norm_eval_le_pow hB hx _).trans ?_
  have hdeg : (map (ψ w) ((frameForm fr c).a ℓ)).totalDegree ≤ (frameForm fr c).skel.k ℓ := by
    refine (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans ?_
    refine (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun x _ => ?_)
    exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ ((frameForm fr c).deg ℓ x))
  have hnorm : ‖map (ψ w) ((frameForm fr c).a ℓ)‖ ≤
      exp ((1 + Real.log (1 + fr.C)) * (frameForm fr c).skel.k ℓ) := by
    unfold FormR.a
    rw [map_prod]
    refine (Finset.norm_prod_le ..).trans ?_
    change _ ≤ exp ((1 + Real.log (1 + fr.C)) * ((∑ x, powIdx x * flen c ℓ x : ℕ) : ℝ))
    rw [Nat.cast_sum, Finset.mul_sum, exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun x _ => ?_
    rw [map_pow]
    refine (norm_pow_le ..).trans ?_
    rw [Nat.cast_mul, show (1 + Real.log (1 + fr.C)) * ((powIdx x : ℝ) * (flen c ℓ x : ℝ)) =
      (powIdx x : ℝ) * ((1 + Real.log (1 + fr.C)) * flen c ℓ x) by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_map_fpoly fr c ℓ x w) _
  exact mul_le_mul hnorm (pow_le_pow_right₀ hB hdeg) (by positivity) (by positivity)

/-! ## The replacement -/

theorem natCast_pow_ne_one {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (m : 𝓞 F) :
    (p : 𝓞 F) ^ s * m ≠ 1 := by
  intro h
  have hpF : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : ((m : 𝓞 F) : F) = algebraMap ℚ F (1 / (p : ℚ) ^ s) := by
    have h' := congrArg (algebraMap (𝓞 F) F) h
    rw [map_mul, map_pow, map_natCast, map_one] at h'
    rw [map_div₀, map_one, map_pow, map_natCast]
    field_simp
    linear_combination h'
  have hint : IsIntegral ℤ (1 / (p : ℚ) ^ s) := by
    have : IsIntegral ℤ (algebraMap ℚ F (1 / (p : ℚ) ^ s)) := h1 ▸ RingOfIntegers.isIntegral_coe m
    exact (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp this
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hq : (p : ℚ) ^ s * n = 1 := by
    have : (n : ℚ) = 1 / (p : ℚ) ^ s := hn
    rw [this, mul_one_div, div_self (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
  have hz : (p : ℤ) ^ s * n = 1 := by exact_mod_cast hq
  have h2 : (2 : ℤ) ≤ (p : ℤ) ^ s := by
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    calc (2 : ℤ) ≤ p := this
      _ = (p : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℤ) ^ s := pow_le_pow_right₀ (by omega) hs
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hz with h3 | h3 <;> omega

/-- **The cheap replacement at an auxiliary prime** (OpenAI's `replace_label` over `𝓞 F`). -/
theorem exists_replacement (hF : Fintype.card (InfinitePlace F) = 1) (fr : Frame F) (c : FCode E k)
    (hE : 0 < E) (z : FAxis E k → ℤ) (hz : (frameForm fr c).IsLabel z) {N : ℕ} (hN : N ≠ 0)
    (hNmem : (N : 𝓞 F) ∈ span {(frameForm fr c).val z 0, (frameForm fr c).val z 1})
    {p s : ℕ} (hp : p.Prime) (hs : 0 < s) :
    ∃ y' : FAxis E k → ℤ, (frameForm fr c).IsLabel y' ∧ (∀ j, (p : ℤ) ^ s ∣ z j - y' j) ∧
      ∀ j, |(y' j : ℝ)| ≤ 32 * fr.C ^ 3 * ((p ^ (s + N.factorization p) : ℕ) : ℝ) ^ ((frameForm fr c).skel.K + 2) *
        exp ((1 + Real.log (1 + fr.C)) * (frameForm fr c).skel.K) := by
  classical
  haveI := subsingleton_of_card_eq_one hF
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  set G := frameForm fr c
  set v := N.factorization p
  set M := p ^ (s + v) with hMdef
  have hp1 : 1 < p := hp.one_lt
  have hMpos : 0 < M := pow_pos hp.pos _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hC := fr.two_le_C
  set cF := 1 + Real.log (1 + fr.C)
  have hcF : 0 ≤ cF := by have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + fr.C by linarith); linarith
  -- lifts
  obtain ⟨y, hy1, hyd⟩ := exists_lift M hMpos z
  have hyB : ∀ j, |(y j : ℝ)| ≤ M := by
    intro j
    rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ y j by linarith [(hy1 j).1]))]
    exact_mod_cast (hy1 j).2
  set A : Fin 3 → 𝓞 F := fun i => G.val y i
  set α : Fin 3 → 𝓞 F := fun i => G.val z i
  have hAα : ∀ i, (M : 𝓞 F) ∣ A i - α i := by
    intro i
    have := eval_sub_dvd (R := 𝓞 F) (m := (M : ℤ)) hyd (G.a i)
    simpa [A, α, FormR.val] using this
  -- the entries at the lift are nonzero
  have hD : ∀ i x b, 0 < eval y (fdig c i x b) := by
    intro i x b
    rw [eval_fdig]
    have hj0 : 0 < flen c i x := Nat.succ_pos _
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j : Fin (flen c i x) =>
      y (fcoord c i x b j) * y none ^ j.val) (fun j _ => mul_nonneg
        (by linarith [(hy1 (fcoord c i x b j)).1])
      (pow_nonneg (by linarith [(hy1 none).1]) _)) (Finset.mem_univ ⟨0, hj0⟩))
    simp only [pow_zero, mul_one]
    linarith [(hy1 (fcoord c i x b ⟨0, hj0⟩)).1]
  have hA0 : ∀ i, A i ≠ 0 := by
    intro i
    simp only [A, FormR.val, FormR.a, map_prod, map_pow]
    refine Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ ?_
    change eval (fun j => (y j : 𝓞 F)) (fpoly fr c i x) ≠ 0
    rw [eval_fpoly]
    exact fr.indep _ _ (hD i x false) (hD i x true).le
  -- the size of the entries at the lift
  set BA := exp (cF * G.skel.K) * (M : ℝ) ^ G.skel.K with hBAdef
  have hBA1 : 1 ≤ BA := one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity)) (one_le_pow₀ hM1)
  have hAle : ∀ i, w₀ ((A i : 𝓞 F) : F) ≤ BA := by
    intro i
    refine (place_val_le fr c w₀ y hM1 hyB i).trans ?_
    have hk : G.skel.k i ≤ G.skel.K := G.skel.k_le i
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hcF))
      (pow_le_pow_right₀ hM1 hk) (by positivity) (by positivity)
  -- Bézout
  obtain ⟨a', b', q, hab⟩ := exists_bezout_mod hN hNmem hp s
  obtain ⟨a, haM, hale⟩ := fr.exists_red M hMpos (a' * 1)
  obtain ⟨b, hbM, hble⟩ := fr.exists_red M hMpos (b' * 1)
  set S := a * A 0 + b * A 1
  set Δ := A 0 + A 1 - A 2
  have hΔ : (M : 𝓞 F) ∣ Δ := by
    have h := hz.1
    have e : Δ = (A 0 - α 0) + (A 1 - α 1) - (A 2 - α 2) := by
      simp only [Δ, α]; rw [← h]; ring
    rw [e]
    exact dvd_sub (dvd_add (hAα 0) (hAα 1)) (hAα 2)
  have hS : (M : 𝓞 F) ∣ S - (p : 𝓞 F) ^ v := by
    have e : S - (p : 𝓞 F) ^ v = (a - a' * 1) * A 0 + (b - b' * 1) * A 1 + a' * (A 0 - α 0) +
        b' * (A 1 - α 1) + (M : 𝓞 F) * q := by
      have : a' * α 0 + b' * α 1 = (p : 𝓞 F) ^ v + (p : 𝓞 F) ^ (s + v) * q := hab
      simp only [S, hMdef]
      push_cast
      linear_combination this
    rw [e]
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) (dvd_mul_of_dvd_right (hAα 0) _))
      (dvd_mul_of_dvd_right (hAα 1) _)) (dvd_mul_right _ _)
    · exact dvd_mul_of_dvd_left (by rw [← neg_sub, dvd_neg]; exact haM) _
    · exact dvd_mul_of_dvd_left (by rw [← neg_sub, dvd_neg]; exact hbM) _
  obtain ⟨e₁, he₁⟩ := hS
  obtain ⟨e₂, he₂⟩ := hΔ
  -- the multipliers `uᵢ = 1 + p^s (e₁ − vᵢ e₂)`
  let vv : Fin 3 → 𝓞 F := ![a, b, 0]
  let m : Fin 3 → 𝓞 F := fun i => e₁ - vv i * e₂
  let u : Fin 3 → 𝓞 F := fun i => 1 + (p : 𝓞 F) ^ s * m i
  have hpv0 : ((p : 𝓞 F) ^ v) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hrel : u 0 * A 0 + u 1 * A 1 = u 2 * A 2 := by
    apply mul_left_cancel₀ hpv0
    have hM' : ((M : ℕ) : 𝓞 F) = (p : 𝓞 F) ^ s * (p : 𝓞 F) ^ v := by
      rw [hMdef]; push_cast; ring
    have hSe : S = (p : 𝓞 F) ^ v + (p : 𝓞 F) ^ s * (p : 𝓞 F) ^ v * e₁ := by
      rw [← hM']; linear_combination he₁
    have hΔe : Δ = (p : 𝓞 F) ^ s * (p : 𝓞 F) ^ v * e₂ := by rw [← hM']; exact he₂
    simp only [u, m, vv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hS' : S = a * A 0 + b * A 1 := rfl
    have hΔ' : Δ = A 0 + A 1 - A 2 := rfl
    linear_combination (-(A 0 + A 1 - A 2)) * hSe + (a * A 0 + b * A 1) * hΔe + Δ * hS' - S * hΔ'
  -- frame coordinates of the multipliers
  have hco := fun i => fr.coord (m i)
  choose m₀ m₁ hm hmb using hco
  let μ : Fin 3 → ℤ × ℤ := fun i => (1 + (p : ℤ) ^ s * m₀ i, (p : ℤ) ^ s * m₁ i)
  have hμu : ∀ i, (((μ i).1 : ℤ) : 𝓞 F) + (((μ i).2 : ℤ) : 𝓞 F) * fr.ω = u i := by
    intro i
    simp only [μ, u]
    rw [hm i]
    push_cast; ring
  let x₀ : Fin E := ⟨0, hE⟩
  let y' := scalePt x₀ fr.t fr.n μ y
  have hval : ∀ i, G.val y' i = u i * A i := by
    intro i
    rw [val_scalePt fr c x₀ rfl μ y i, hμu]
  have hu0 : ∀ i, u i ≠ 0 := by
    intro i h0
    apply natCast_pow_ne_one (F := F) hp hs (-m i)
    have : 1 + (p : 𝓞 F) ^ s * m i = 0 := h0
    linear_combination -this
  refine ⟨y', ⟨?_, fun i => ?_⟩, fun j => ?_, fun j => ?_⟩
  · rw [hval, hval, hval]; exact hrel
  · rw [hval]; exact mul_ne_zero (hu0 i) (hA0 i)
  · -- congruence
    have h1 : (p : ℤ) ^ s ∣ z j - y j := by
      have : (p : ℤ) ^ s ∣ (M : ℤ) := by
        rw [hMdef]; push_cast; exact pow_dvd_pow _ (Nat.le_add_right _ _)
      rw [← neg_sub, dvd_neg]; exact this.trans (hyd j)
    have h2 := scalePt_congr x₀ fr.t fr.n μ y (m := (p : ℤ) ^ s)
      (fun i => by simp [μ]) (fun i => by simp [μ]) j
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  · -- size, through the norms `‖ψ w₀ ·‖`
    set ψ0 := ψ w₀
    have hMR : (0 : ℝ) < M := by positivity
    have hpsM : ((p : ℝ) ^ s) ≤ M := by
      rw [hMdef]; push_cast
      exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (Nat.le_add_right _ _)
    have hpvM : ((p : ℝ) ^ v) ≤ M := by
      rw [hMdef]; push_cast
      exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (Nat.le_add_left _ _)
    have hps1 : (1 : ℝ) ≤ (p : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    have hψM : ‖ψ0 (M : 𝓞 F)‖ = M := by rw [map_natCast, Complex.norm_natCast]
    have hψp : ‖ψ0 ((p : 𝓞 F) ^ v)‖ = (p : ℝ) ^ v := by
      rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast]
    have hA' : ∀ i, ‖ψ0 (A i)‖ ≤ BA := fun i => by rw [← place_eq_norm]; exact hAle i
    have ha' : ‖ψ0 a‖ ≤ M * (1 + fr.C) := by rw [← place_eq_norm]; exact hale w₀
    have hb' : ‖ψ0 b‖ ≤ M * (1 + fr.C) := by rw [← place_eq_norm]; exact hble w₀
    have he₁w : ‖ψ0 e₁‖ ≤ 2 * (1 + fr.C) * BA + 1 := by
      have h := congrArg (fun r : 𝓞 F => ‖ψ0 r‖) he₁
      simp only [map_mul, norm_mul, hψM] at h
      have hSw : ‖ψ0 (S - (p : 𝓞 F) ^ v)‖ ≤ (2 * (1 + fr.C) * BA + 1) * M := by
        simp only [S]
        rw [map_sub, map_add, map_mul, map_mul]
        refine (norm_sub_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        rw [norm_mul, norm_mul, hψp]
        have h1 := mul_le_mul ha' (hA' 0) (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul hb' (hA' 1) (norm_nonneg _) (by positivity)
        nlinarith
      rw [h] at hSw
      have : ‖ψ0 e₁‖ * M ≤ (2 * (1 + fr.C) * BA + 1) * M := by linarith
      exact le_of_mul_le_mul_right this hMR
    have he₂w : ‖ψ0 e₂‖ * M ≤ 3 * BA := by
      have h := congrArg (fun r : 𝓞 F => ‖ψ0 r‖) he₂
      simp only [map_mul, norm_mul, hψM] at h
      have hΔw : ‖ψ0 Δ‖ ≤ 3 * BA := by
        simp only [Δ]
        rw [map_sub, map_add]
        refine (norm_sub_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        linarith [hA' 0, hA' 1, hA' 2]
      rw [h] at hΔw
      linarith
    have hvv : ∀ i, ‖ψ0 (vv i)‖ ≤ M * (1 + fr.C) := by
      intro i
      fin_cases i
      · exact ha'
      · exact hb'
      · show ‖ψ0 (vv 2)‖ ≤ M * (1 + fr.C)
        have : vv 2 = 0 := rfl
        rw [this, map_zero, norm_zero]
        positivity
    have hmw : ∀ i, w₀ ((m i : 𝓞 F) : F) ≤ 6 * (1 + fr.C) * BA := by
      intro i
      rw [place_eq_norm]
      simp only [m]
      rw [map_sub, map_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have h2 : ‖ψ0 (vv i)‖ * ‖ψ0 e₂‖ ≤ 3 * (1 + fr.C) * BA := by
        calc ‖ψ0 (vv i)‖ * ‖ψ0 e₂‖ ≤ M * (1 + fr.C) * ‖ψ0 e₂‖ :=
              mul_le_mul_of_nonneg_right (hvv i) (norm_nonneg _)
          _ = (1 + fr.C) * (‖ψ0 e₂‖ * M) := by ring
          _ ≤ (1 + fr.C) * (3 * BA) := mul_le_mul_of_nonneg_left he₂w (by linarith)
          _ = 3 * (1 + fr.C) * BA := by ring
      nlinarith
    have hX1 : (1 : ℝ) ≤ (p : ℝ) ^ s * fr.C * (1 + fr.C) * BA := by
      have h1 : (1 : ℝ) ≤ (p : ℝ) ^ s * fr.C := one_le_mul_of_one_le_of_one_le hps1 (by linarith)
      have h2 : (1 : ℝ) ≤ (p : ℝ) ^ s * fr.C * (1 + fr.C) :=
        one_le_mul_of_one_le_of_one_le h1 (by linarith)
      exact one_le_mul_of_one_le_of_one_le h2 hBA1
    have hU : ∀ i, |((μ i).1 : ℝ)| + |((μ i).2 : ℝ)| ≤
        1 + 12 * ((p : ℝ) ^ s * fr.C * (1 + fr.C) * BA) := by
      intro i
      have hb := hmb i w₀
      simp only [μ]
      push_cast
      have hm6 := hmw i
      have hC0 : 0 ≤ fr.C := by linarith
      have hq0 : fr.C * w₀ ((m i : 𝓞 F) : F) ≤ fr.C * (6 * (1 + fr.C) * BA) :=
        mul_le_mul_of_nonneg_left hm6 hC0
      have e1 : |1 + (p : ℝ) ^ s * (m₀ i : ℝ)| ≤ 1 + (p : ℝ) ^ s * (fr.C * (6 * (1 + fr.C) * BA)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_mul, abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left (hb.1.trans hq0) (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ s)
        linarith
      have e2 : |(p : ℝ) ^ s * (m₁ i : ℝ)| ≤ (p : ℝ) ^ s * (fr.C * (6 * (1 + fr.C) * BA)) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hb.2.trans hq0) (by positivity)
      have : (p : ℝ) ^ s * (fr.C * (6 * (1 + fr.C) * BA)) = 6 * ((p : ℝ) ^ s * fr.C * (1 + fr.C) * BA) := by
        ring
      linarith
    refine (scalePt_le fr x₀ μ y hyB hU j).trans ?_
    set X := (p : ℝ) ^ s * fr.C * (1 + fr.C) * BA with hXdef
    have hstep : (1 + (1 + 12 * X)) ≤ 14 * X := by linarith
    have hC0 : 0 < fr.C := by linarith
    have hBA0 : 0 < BA := by linarith
    have key : (1 + fr.C) * (1 + (1 + 12 * X)) * M ≤
        32 * fr.C ^ 3 * (exp (cF * G.skel.K) * (M : ℝ) ^ (G.skel.K + 2)) := by
      have hC1 : 1 + fr.C ≤ 3 / 2 * fr.C := by linarith
      calc (1 + fr.C) * (1 + (1 + 12 * X)) * M ≤ (1 + fr.C) * (14 * X) * M := by gcongr
        _ = 14 * fr.C * (1 + fr.C) ^ 2 * BA * ((p : ℝ) ^ s * M) := by rw [hXdef]; ring
        _ ≤ 14 * fr.C * (3 / 2 * fr.C) ^ 2 * BA * ((M : ℝ) * M) := by gcongr
        _ = 63 / 2 * (fr.C ^ 3 * (BA * (M : ℝ) ^ 2)) := by ring
        _ ≤ 32 * (fr.C ^ 3 * (BA * (M : ℝ) ^ 2)) := by
            have : 0 ≤ fr.C ^ 3 * (BA * (M : ℝ) ^ 2) := by positivity
            linarith
        _ = 32 * fr.C ^ 3 * (exp (cF * G.skel.K) * (M : ℝ) ^ (G.skel.K + 2)) := by
            rw [hBAdef, pow_add]; ring
    refine key.trans (le_of_eq ?_)
    ring

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.exists_replacement
