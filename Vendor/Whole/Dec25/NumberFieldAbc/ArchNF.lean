import Vendor.Whole.Dec25.NumberFieldAbc.QuadCoords
import OAI.NumberTheory.ABC.Rational.ProbesBounds

/-!
# Archimedean bounds for probes over `𝓞 F` at an infinite place

Step 4 of the number-field form of OpenAI's `build` (`NOTES.md`). OpenAI's coefficient 1-norm
(`Transcendence/Shared/MvPolynomial/Norm.lean`) is generic over seminormed rings; here the coefficients of a form
over `𝓞 F` are mapped to `ℂ` by the embedding of an infinite place `w` (`ψ w`).

* `FormR.place_S_le`: OpenAI's `abs_S_le` for `FormR (𝓞 F)`: if the factors have `‖ψ(g)‖ ≤ exp(c n)` and the point
  has `|zᵢ| ≤ exp a + 1`, every probe entry has `w(S) ≤ exp((a + 2 + c)(μ + 2) T)`.
* `norm_map_fpoly`: the factors of `frameForm` have `‖ψ(g)‖ ≤ exp((1 + log(1 + C)) n)`.
* `frame_cost_global`, `frame_cost_first`, `frame_pay_errors`: OpenAI's private `cost_global`, `cost_first`,
  `pay_errors` (`Rational/ProbesArch.lean`) for the degree data of any integer form, stated with the entry costs as
  hypotheses.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField NumberField.InfinitePlace Module MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace RH.NumberFieldAbc

variable {F : Type} [Field F] [NumberField F]

/-- The coefficients at an infinite place. -/
def ψ (w : InfinitePlace F) : 𝓞 F →+* ℂ := w.embedding.comp (algebraMap (𝓞 F) F)

theorem place_eq_norm (w : InfinitePlace F) (y : 𝓞 F) : w (y : F) = ‖ψ w y‖ :=
  (w.norm_embedding_eq _).symm

theorem ψ_intCast (w : InfinitePlace F) (m : ℤ) : ‖ψ w (m : 𝓞 F)‖ = |(m : ℝ)| := by
  rw [map_intCast, Complex.norm_intCast]

/-- Copied from OAI `Rational/ProbesBounds.lean` (`norm_translate`, private), over `ℂ` and with a coefficient
bound `exp(c d)`. -/
theorem norm_translate_C {σ : Type} {a d c : ℝ} {z : σ → ℂ} (ha : 0 ≤ a)
    (hz : ∀ i, ‖z i‖ ≤ exp a + 1) (P : MvPolynomial σ ℂ) (hn : ‖P‖ ≤ exp (c * d))
    (hd : (P.totalDegree : ℝ) ≤ d) :
    ‖translate z P‖ ≤ exp ((a + 2 + c) * d) := by
  have hX (i : σ) : ‖MvPolynomial.C (z i) + X i‖ ≤ exp (a + 2) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_C, norm_X, exp_add]
    linarith only [hz i, one_le_exp ha,
      mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos a).le]
  refine (norm_bind₁_le_pow (one_le_exp (by positivity)) hX P).trans ?_
  have h1 : exp (a + 2) ^ P.totalDegree ≤ exp ((a + 2) * d) := by
    rw [← exp_nat_mul, exp_le_exp, mul_comm]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  calc ‖P‖ * exp (a + 2) ^ P.totalDegree ≤ exp (c * d) * exp ((a + 2) * d) :=
        mul_le_mul hn h1 (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

theorem FormR.degree_h {σ : Type} {E : ℕ} (G : FormR (𝓞 F) σ E) (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) :
    (G.h ε T J ℓ).totalDegree ≤ G.skel.degH ε T J ℓ := by
  refine (totalDegree_finsetProd ..).trans ?_
  exact Finset.sum_le_sum (fun x _ =>
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (G.deg ℓ x)))

/-- **OpenAI's `abs_S_le` at an infinite place**, for forms over `𝓞 F`. -/
theorem FormR.place_S_le {σ : Type} {E : ℕ} (G : FormR (𝓞 F) σ E) (w : InfinitePlace F) {ε : ℝ}
    (hε : 0 ≤ ε) {T J : ℕ} (hT : 0 < T) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {z : σ → ℤ}
    (hz : ∀ i, |(z i : ℝ)| ≤ exp a + 1) (ℓ : Fin 3)
    (hg : ∀ x, ‖map (ψ w) (G.g ℓ x)‖ ≤ exp (c * G.n ℓ x)) (r : G.Row ε T J) (j : Mon σ J) :
    w ((G.S ε T J z ℓ r j : 𝓞 F) : F) ≤ exp ((a + 2 + c) * (G.skel.mu ε ℓ + 2) * T) := by
  rcases r with ⟨ℓ', m⟩
  rw [place_eq_norm, FormR.S_apply]
  split
  case isFalse => rw [map_zero, norm_zero]; exact (exp_pos _).le
  case isTrue h =>
    change ℓ' = ℓ at h
    subst ℓ'
    have hb := budget (J := J) G.skel hε hT ℓ
    rw [← coeff_map, map_translate]
    refine (norm_coeff_le ..).trans ?_
    set D : ℝ := (G.skel.degH ε T J ℓ : ℝ) + G.skel.L ε T J ℓ
    have hD : 0 ≤ D := by positivity
    have hDle : D ≤ (G.skel.mu ε ℓ + 2) * T := hb
    have hz' : ∀ i, ‖((ψ w) ∘ fun i => ((z i : ℤ) : 𝓞 F)) i‖ ≤ exp a + 1 := by
      intro i
      simp only [Function.comp]
      rw [ψ_intCast]
      exact hz i
    have hn : ‖map (ψ w) (G.h ε T J ℓ * monomial m.val 1)‖ ≤ exp (c * D) := by
      rw [map_mul, map_monomial, map_one]
      refine (norm_mul_le ..).trans ?_
      rw [norm_monomial, norm_one, mul_one]
      have hh : ‖map (ψ w) (G.h ε T J ℓ)‖ ≤ exp (c * G.skel.degH ε T J ℓ) := by
        unfold FormR.h Form.degH
        rw [map_prod, Nat.cast_sum, Finset.mul_sum, exp_sum]
        refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod (by intros; positivity) ?_)
        intro x _
        rw [map_pow]
        refine (norm_pow_le ..).trans ?_
        rw [Nat.cast_mul, show c * ((quota' ε T J x : ℝ) * (G.skel.n ℓ x : ℝ)) =
          (quota' ε T J x : ℝ) * (c * G.n ℓ x) by simp [FormR.skel, FormR.toForm]; ring,
          exp_nat_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (hg x) _
      refine hh.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc))
      simp only [D]
      linarith [(Nat.cast_nonneg (G.skel.L ε T J ℓ) : (0 : ℝ) ≤ _)]
    have hd : ((map (ψ w) (G.h ε T J ℓ * monomial m.val 1)).totalDegree : ℝ) ≤ D := by
      have h1 := (Finset.sup_mono (MvPolynomial.support_map_subset (ψ w)
        (G.h ε T J ℓ * monomial m.val 1))).trans ((totalDegree_mul _ _).trans
        (add_le_add (FormR.degree_h G ε T J ℓ) ((totalDegree_monomial_le ..).trans m.le)))
      have : (map (ψ w) (G.h ε T J ℓ * monomial m.val 1)).totalDegree ≤
          G.skel.degH ε T J ℓ + G.skel.L ε T J ℓ := h1
      simp only [D]
      exact_mod_cast this
    refine (norm_translate_C ha hz' _ hn hd).trans (exp_le_exp.mpr ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hDle (by linarith)

/-! ## The factors of `frameForm` -/

theorem norm_map_intPoly {σ : Type} (w : InfinitePlace F) (P : MvPolynomial σ ℤ) :
    ‖map (ψ w) (map (Int.castRingHom (𝓞 F)) P)‖ = ‖P‖ := by
  rw [map_map, show (ψ w).comp (Int.castRingHom (𝓞 F)) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  exact MvPolynomial.norm_map (φ := Int.castRingHom ℂ) (fun n => by simp [Int.norm_eq_abs]) P

theorem norm_map_fpoly {E k : ℕ} (fr : Frame F) (c : FCode E k) (ℓ : Fin 3) (x : Fin E)
    (w : InfinitePlace F) :
    ‖map (ψ w) (fpoly fr c ℓ x)‖ ≤ exp ((1 + Real.log (1 + fr.C)) * flen c ℓ x) := by
  have hC := fr.two_le_C
  have hlen : (1 : ℝ) ≤ flen c ℓ x := by exact_mod_cast Nat.succ_pos _
  have h1 : ‖map (ψ w) (fpoly fr c ℓ x)‖ ≤ (1 + fr.C) * flen c ℓ x := by
    unfold fpoly
    rw [map_add, map_mul, map_C]
    refine (norm_add_le ..).trans ?_
    rw [norm_map_intPoly]
    refine (add_le_add le_rfl (norm_mul_le ..)).trans ?_
    rw [norm_C, norm_map_intPoly]
    have hd1 := Digits.norm_le (n := flen c ℓ x) (none : FAxis E k) (fcoord c ℓ x false)
    have hd2 := Digits.norm_le (n := flen c ℓ x) (none : FAxis E k) (fcoord c ℓ x true)
    have hω : ‖ψ w fr.ω‖ ≤ fr.C := by rw [← place_eq_norm]; exact fr.ω_le w
    change ‖Digits.poly none (fcoord c ℓ x false)‖ + ‖ψ w fr.ω‖ * ‖Digits.poly none (fcoord c ℓ x true)‖ ≤ _
    nlinarith [norm_nonneg (Digits.poly (none : FAxis E k) (fcoord c ℓ x true)), norm_nonneg (ψ w fr.ω)]
  refine h1.trans ?_
  have hpos : 0 < 1 + fr.C := by linarith
  have e : exp ((1 + Real.log (1 + fr.C)) * flen c ℓ x) =
      exp (flen c ℓ x : ℝ) * (1 + fr.C) ^ flen c ℓ x := by
    rw [add_mul, one_mul, exp_add, mul_comm (Real.log _), ← Real.log_rpow hpos,
      Real.exp_log (by positivity), Real.rpow_natCast]
  rw [e, mul_comm]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · linarith [add_one_le_exp (flen c ℓ x : ℝ)]
  · exact le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)

/-! ## The cost bookkeeping (OpenAI's `ProbesArch`) -/

/-- Copied from OAI `Rational/ProbesArch.lean` (`cost_global`, private): the global budget from the entry
budgets. -/
theorem frame_cost_global {E k : ℕ} (fr : Frame F) (c : FCode E k) {step B₀ : ℝ}
    (hcost : ∀ ℓ, ((frameForm fr c).skel.k ℓ : ℝ) * step ≤ B₀) :
    ((frameForm fr c).skel.K : ℝ) * step ≤ B₀ := by
  obtain ⟨ℓ, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ℓ => ∑ x, powIdx x * flen c ℓ x)
  have : (frameForm fr c).skel.K = (frameForm fr c).skel.k ℓ := h
  rw [this]
  exact hcost ℓ

/-- Copied from OAI `Rational/ProbesArch.lean` (`cost_first`, private): allocate `1/2 − ε` to the first entry. -/
theorem frame_cost_first {σ : Type} {E : ℕ} (G : Form σ E) {ε step H L₀ : ℝ} (hε : 0 ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hs : 0 ≤ step) (hK : (G.K : ℝ) * step ≤ H + ε * H)
    (hk0 : (G.k 0 : ℝ) * step ≤ L₀ + ε * H) (hL₀ : 0 ≤ L₀) :
    G.mu ε 0 * step ≤ (H + L₀) / 2 + 2 * ε * H := by
  have hp' : 0 ≤ 1 / 2 - ε := sub_nonneg.mpr hε2
  rw [Form.mu, if_pos rfl]
  linear_combination (1 / 2 + ε) * hK + (1 / 2 - ε) * hk0 + ε * hL₀

/-- Copied from OAI `Rational/ProbesArch.lean` (`pay_errors`, private), with the coefficient cost `c`. -/
theorem frame_pay_errors {mu step c εH : ℝ} (h1 : 2 * step ≤ εH) (h2 : (2 + c) * (mu + 2) ≤ 2 * εH) :
    (step + 2 + c) * (mu + 2) ≤ mu * step + 3 * εH := by
  nlinarith

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.FormR.place_S_le
#print axioms RH.NumberFieldAbc.norm_map_fpoly
