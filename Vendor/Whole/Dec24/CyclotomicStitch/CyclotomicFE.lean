import Vendor.Whole.Dec24.CyclotomicStitch.CyclotomicZeta
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hecke's functional equation for `ℚ(ζ_p)` from the functional equations of the `L(χ, s)` mod `p`

For an odd prime `p` and `K = ℚ(ζ_p)`, the completed Dedekind zeta function in the Γ-form of `RH.NFExplicit.completed`,
`Λ_K(s) = |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} g(s)/(s − 1)` for a continuation `g` of `(s − 1) ζ_K(s)`, satisfies
`Λ_K(1 − s) = Λ_K(s)` off the integers, as soon as every real character `χ ≠ 1` mod `p` has root number `1`
(`completedDedekind_one_sub`). The pieces:
- `ζ_K(s) = ζ(s) ∏_{χ ≠ 1} L(χ, s)` (`dedekindZeta_eq`): the place over `p` is unique, of norm `p`
  (Mathlib's `inertiaDeg_eq_of_prime`, `ramificationIdx_eq_of_prime`), in the omitted Euler product
  `RH.CyclotomicStitch.dedekindZeta_mul_omitDen`;
- `|d_K| = p^{p−2}`, `r₁ = 0`, `r₂ = (p − 1)/2` (Mathlib's `discr_prime`, `nrRealPlaces_eq_zero`,
  `nrComplexPlaces_eq_totient_div_two`), and half the characters are even, so
  `Γ_ℂ(s)^{(p−1)/2} = ∏_χ gammaFactor χ s` (`prod_gammaFactor`);
- hence `Λ_K(s) = ξ(s) ∏_{χ ≠ 1} p^{s/2} Λ(χ, s)` (`completedDedekind_eq`), and Mathlib's functional equations
  `completedRiemannZeta_one_sub` and `IsPrimitive.completedLFunction_one_sub` give the equation, with the root numbers
  cancelling in pairs `ε(χ) ε(χ⁻¹) = 1` (`rootNumber_mul_rootNumber_inv`) and the real `χ` fixed by the hypothesis.

The hypothesis holds at `p = 3` and `p = 5` (`gaussSign_three`, `gaussSign_five`), so Hecke's equation holds for every
continuation at `ℚ(ζ_3)` and `ℚ(ζ_5)`, OpenAI's included (`openai_continuation_three`, `openai_continuation_five`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CyclotomicStitch.FE

open NumberField NumberField.InfinitePlace OAI.NumberTheory.Transcendence.Arith

/- grh-compact's `Lib.General.LinearAlgebra.Base` makes `Classical.decEq` a global instance of priority 101; the finite
computations in `ZMod 3` and `ZMod 5` below need Mathlib's computable one. -/
attribute [local instance 1000] ZMod.decidableEq

/-- The completed Dedekind zeta function through `g` in the Γ-form: `|d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} g(s)/(s − 1)`.
It is the body of `RH.NFExplicit.completed`, the object of the open input `HeckeFE` of the von Koch route for number
fields. -/
def completedDedekind (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((|discr K| : ℝ) : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
    (g s / (s - 1))

variable (p : ℕ) [hp : Fact p.Prime]

/-- A prime is nonzero, as the instance `NeZero p` that the characters mod `p` need. -/
theorem neZero_of_prime : NeZero p := ⟨hp.out.ne_zero⟩

attribute [local instance] neZero_of_prime

/-! ## The place over `p` -/

/-- Every place of `ℚ(ζ_p)` over `p` has norm `p` and degree `p − 1` (total ramification). -/
theorem absNorm_deg_of_resPrime (v : OAI.NumberTheory.Transcendence.Arith.FinPlace (CyclotomicField p ℚ)) (hv : v.resPrime.val = p) :
    Ideal.absNorm v.asIdeal = p ∧ v.deg = p - 1 := by
  have := liesOver_of_resPrime ⟨p, hp.out⟩ v (Subtype.ext hv)
  have hf : v.f = 1 :=
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime p (CyclotomicField p ℚ) v.asIdeal
  have he : v.e = p - 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime p (CyclotomicField p ℚ) v.asIdeal
  refine ⟨?_, ?_⟩
  · rw [v.absNorm_eq, hv, hf, pow_one]
  · rw [FinPlace.deg, he, hf, mul_one]

/-- There is exactly one place of `ℚ(ζ_p)` over `p`. -/
theorem card_pPlaces : (pPlaces (CyclotomicField p ℚ) p).card = 1 := by
  have h := RH.OpenAIERH.Join.sum_deg_pPlaces (K := CyclotomicField p ℚ) ⟨p, hp.out⟩
  rw [Finset.sum_congr rfl fun v hv => (absNorm_deg_of_resPrime p v (mem_pPlaces.1 hv)).2, Finset.sum_const,
    smul_eq_mul, IsCyclotomicExtension.Rat.finrank p (CyclotomicField p ℚ), Nat.totient_prime hp.out] at h
  have h0 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  exact Nat.eq_of_mul_eq_mul_right h0 (by rw [one_mul]; exact h)

/-- `∏_{v | p} (1 − Nv^{−s}) = 1 − p^{−s}` on `ℚ(ζ_p)`. -/
theorem omitDen_eq (s : ℂ) : omitDen (CyclotomicField p ℚ) p s = 1 - (p : ℂ) ^ (-s) := by
  rw [omitDen, placesOver, Nat.Prime.primeFactors hp.out, Finset.singleton_biUnion]
  rw [Finset.prod_congr rfl (g := fun _ => 1 - (p : ℂ) ^ (-s)) fun v hv => by
    rw [(absNorm_deg_of_resPrime p v (mem_pPlaces.1 hv)).1]]
  rw [Finset.prod_const, card_pPlaces, pow_one]

/-- `1 − p^{−s} ≠ 0` for `Re s > 0`. -/
theorem one_sub_prime_cpow_ne_zero {s : ℂ} (hs : 0 < s.re) : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h' : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h).symm
  have hn := Complex.norm_natCast_cpow_of_pos hp.out.pos (-s)
  rw [h', norm_one, Complex.neg_re] at hn
  have hlt : ((p : ℕ) : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.out.one_lt) (by linarith)
  linarith

/-! ## `ζ_{ℚ(ζ_p)} = ζ · ∏_{χ ≠ 1} L(χ, ·)` -/

/-- `∏_{χ mod p} L(χ, s) = (1 − p^{−s}) ζ(s) ∏_{χ ≠ 1} L(χ, s)` for `s ≠ 1`. -/
theorem prod_LFunction_eq {s : ℂ} (hs : s ≠ 1) :
    ∏ χ : DirichletCharacter ℂ p, χ.LFunction s =
      (1 - (p : ℂ) ^ (-s)) * (riemannZeta s * ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ.LFunction s) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 1)]
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := p) hs
  rw [Nat.Prime.primeFactors hp.out, Finset.prod_singleton] at h
  rw [show (1 : DirichletCharacter ℂ p).LFunction s = DirichletCharacter.LFunctionTrivChar p s from rfl, h]
  ring

/-- **`ζ_{ℚ(ζ_p)}(s) = ζ(s) ∏_{χ ≠ 1 mod p} L(χ, s)`** for `Re s > 1`, with every place included. On the proof path:
the full Euler product of the Dedekind zeta of `ℚ(ζ_p)` as a product of primitive `L`-functions, the form whose factors
carry Mathlib's functional equations. -/
theorem dedekindZeta_eq {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (CyclotomicField p ℚ) s = riemannZeta s * ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ.LFunction s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have h := dedekindZeta_mul_omitDen (N := p) hs
  rw [omitDen_eq, prod_LFunction_eq p hs1] at h
  have hne := one_sub_prime_cpow_ne_zero p (s := s) (by linarith)
  exact mul_right_cancel₀ hne (by rw [h]; ring)

/-- Every continuation `g` of `(s − 1) ζ_{ℚ(ζ_p)}` has `g(s)/(s − 1) = ζ(s) ∏_{χ ≠ 1} L(χ, s)` on `ℂ ∖ {1}`. -/
theorem continuation_eq (g : ℂ → ℂ) (hgd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField p ℚ) s) {s : ℂ} (hs : s ≠ 1) :
    g s / (s - 1) = riemannZeta s * ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ.LFunction s := by
  have hZ : DifferentiableOn ℂ (fun s => g s / (s - 1)) {1}ᶜ := fun z hz =>
    ((hgd z).div (differentiableAt_id.sub_const 1) (sub_ne_zero.2 hz)).differentiableWithinAt
  have hW : DifferentiableOn ℂ (fun s => riemannZeta s * ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ.LFunction s) {1}ᶜ :=
    fun z hz => ((differentiableAt_riemannZeta hz).mul (DifferentiableAt.fun_finsetProd fun χ hχ =>
      (DirichletCharacter.differentiable_LFunction (Finset.ne_of_mem_erase hχ)).differentiableAt)).differentiableWithinAt
  exact RH.ERHBridge.ERHBridge.eqOn_compl_one
    (fun s => riemannZeta s * ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ.LFunction s) _ _ hZ
    (fun s hs' => by
      have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at hs')
      show g s / (s - 1) = _
      rw [hg s hs', mul_div_cancel_left₀ _ hs1, dedekindZeta_eq p hs'])
    hW (fun _ _ => rfl) hs

/-! ## The characters mod `p` -/

/-- Every nontrivial character mod `p` is primitive. -/
theorem isPrimitive_of_ne_one {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have hd := χ.conductor_dvd_level
  have h1 : χ.conductor ≠ 1 := fun h => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h)
  rcases (Nat.dvd_prime hp.out).1 hd with h | h
  · exact absurd h h1
  · exact h

/-- `−1` has order `2` in `(ℤ/p)ˣ` for `p ≠ 2`. -/
theorem orderOf_neg_one_units (hp2 : p ≠ 2) : orderOf (-1 : (ZMod p)ˣ) = 2 := by
  rw [← orderOf_units, Units.val_neg, Units.val_one, orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg hp2]

/-- Half the characters mod `p` are even: `#{χ : χ(−1) = ζ} · 2 = p − 1` for `ζ = ±1`. -/
theorem card_parity (hp2 : p ≠ 2) {ζ : ℂ} (hζ : ζ ^ 2 = 1) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ (-1) = ζ)).card * 2 = p - 1 := by
  have h := card_filter_apply_eq_mul_orderOf (N := p) (-1 : (ZMod p)ˣ) (ζ := ζ)
    (by rw [orderOf_neg_one_units p hp2]; exact hζ)
  rw [orderOf_neg_one_units p hp2, Nat.totient_prime hp.out] at h
  simpa only [Units.val_neg, Units.val_one] using h

/-- `#{χ even} = (p − 1)/2`. -/
theorem card_even (hp2 : p ≠ 2) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.Even)).card = (p - 1) / 2 := by
  have h := card_parity p hp2 (ζ := 1) (one_pow 2)
  rw [← h, Nat.mul_div_cancel _ two_pos]
  rfl

/-- `#{χ odd} = (p − 1)/2`. -/
theorem card_not_even (hp2 : p ≠ 2) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ p => ¬ χ.Even)).card = (p - 1) / 2 := by
  have h := card_parity p hp2 (ζ := -1) (by norm_num)
  rw [← h, Nat.mul_div_cancel _ two_pos]
  congr 1
  refine Finset.filter_congr fun χ _ => ?_
  constructor
  · intro hne
    exact χ.even_or_odd.resolve_left hne
  · intro hodd heven
    have : (1 : ℂ) = -1 := heven.symm.trans hodd
    norm_num at this

/-- **`∏_{χ mod p} gammaFactor χ s = Γ_ℂ(s)^{(p−1)/2}`**: `Γ_ℝ(s)` for the `(p − 1)/2` even characters and
`Γ_ℝ(s + 1)` for the `(p − 1)/2` odd ones, with `Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)`. -/
theorem prod_gammaFactor (hp2 : p ≠ 2) (s : ℂ) :
    ∏ χ : DirichletCharacter ℂ p, χ.gammaFactor s = Complex.Gammaℂ s ^ ((p - 1) / 2) := by
  have h1 : ∏ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => χ.Even), χ.gammaFactor s =
      Complex.Gammaℝ s ^ ((p - 1) / 2) := by
    rw [Finset.prod_congr rfl fun χ hχ => (Finset.mem_filter.1 hχ).2.gammaFactor_def s, Finset.prod_const,
      card_even p hp2]
  have h2 : ∏ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ p => ¬ χ.Even), χ.gammaFactor s =
      Complex.Gammaℝ (s + 1) ^ ((p - 1) / 2) := by
    rw [Finset.prod_congr rfl fun χ hχ =>
      (χ.even_or_odd.resolve_left (Finset.mem_filter.1 hχ).2).gammaFactor_def s, Finset.prod_const,
      card_not_even p hp2]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun χ : DirichletCharacter ℂ p => χ.Even), h1, h2,
    ← mul_pow, Complex.Gammaℝ_mul_Gammaℝ_add_one]

/-- `p − 2` characters mod `p` are nontrivial. -/
theorem card_erase_one (hp2 : p ≠ 2) : (Finset.univ.erase (1 : DirichletCharacter ℂ p)).card = p - 2 := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun χ : DirichletCharacter ℂ p => χ.Even)
  rw [card_even p hp2, card_not_even p hp2] at h
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), ← h]
  have : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by
    have h' := card_parity p hp2 (ζ := 1) (one_pow 2)
    omega
  omega

/-! ## The Γ-form -/

/-- Off the integers `Γ_ℝ(s) ≠ 0` (its zeros are the poles of `Γ(s/2)`, at `s = 0, −2, −4, …`). -/
theorem gammaR_ne_zero {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) : Complex.Gammaℝ s ≠ 0 := by
  rw [Ne, Complex.Gammaℝ_eq_zero_iff]
  rintro ⟨n, rfl⟩
  exact hs (-(2 * n)) (by push_cast; ring)

omit hp in
/-- Off the integers every `gammaFactor χ s` (`Γ_ℝ(s)` or `Γ_ℝ(s + 1)`) is nonzero, so `L(χ, s)` is
`Λ(χ, s) / gammaFactor χ s` there. -/
theorem gammaFactor_ne_zero (χ : DirichletCharacter ℂ p) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]; exact gammaR_ne_zero hs
  · rw [h.gammaFactor_def]
    refine gammaR_ne_zero fun n hn => hs (n - 1) ?_
    push_cast
    linear_combination hn

/-- `|d_{ℚ(ζ_p)}|^{s/2} = (p^{s/2})^{p−2}`. -/
theorem absDiscr_cpow (s : ℂ) :
    ((|discr (CyclotomicField p ℚ)| : ℝ) : ℂ) ^ (s / 2) = ((p : ℂ) ^ (s / 2)) ^ (p - 2) := by
  have hd := IsCyclotomicExtension.Rat.discr_prime p (CyclotomicField p ℚ)
  have habs : (|(discr (CyclotomicField p ℚ) : ℝ)|) = ((p ^ (p - 2) : ℕ) : ℝ) := by
    rw [hd]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
  rw [habs, Complex.ofReal_natCast, natCast_pow_cpow]

/-- **`Λ_{ℚ(ζ_p)}(s) = ξ(s) ∏_{χ ≠ 1} p^{s/2} Λ(χ, s)`** off the integers, for every continuation `g`: the completed
Dedekind zeta function in the Γ-form is the completed Riemann zeta function times the completed `L(χ, s)` with their
conductor factors. -/
theorem completedDedekind_eq (hp2 : p ≠ 2) (g : ℂ → ℂ) (hgd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField p ℚ) s)
    {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    completedDedekind (CyclotomicField p ℚ) g s =
      completedRiemannZeta s * ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), ((p : ℂ) ^ (s / 2) * χ.completedLFunction s) := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hs1 : s ≠ 1 := by simpa using hs 1
  have hp1 : p ≠ 1 := hp.out.ne_one
  have hG := gammaR_ne_zero hs
  have hxi : completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hG]
  have hΛ : ∀ χ : DirichletCharacter ℂ p, χ.completedLFunction s = χ.gammaFactor s * χ.LFunction s := by
    intro χ
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hp1),
      mul_div_cancel₀ _ (gammaFactor_ne_zero p χ hs)]
  have hΓ : Complex.Gammaℂ s ^ ((p - 1) / 2) =
      Complex.Gammaℝ s * ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ.gammaFactor s := by
    rw [← prod_gammaFactor p hp2 s, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 1),
      (show (1 : DirichletCharacter ℂ p).Even from MulChar.one_apply isUnit_one.neg).gammaFactor_def]
  have hr1 : nrRealPlaces (CyclotomicField p ℚ) = 0 :=
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := p) (CyclotomicField p ℚ)
      (lt_of_le_of_ne hp.out.two_le (Ne.symm hp2))
  have hr2 : nrComplexPlaces (CyclotomicField p ℚ) = (p - 1) / 2 := by
    rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two p (CyclotomicField p ℚ),
      Nat.totient_prime hp.out]
  unfold completedDedekind
  rw [absDiscr_cpow, hr1, hr2, pow_zero, mul_one, continuation_eq p g hgd hg hs1, hΓ, hxi]
  simp only [hΛ]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, card_erase_one p hp2]
  ring

/-! ## Root numbers -/

/-- `ε(χ) ε(χ⁻¹) = 1` for every nontrivial `χ` mod `p`: `g(χ) g(χ⁻¹) = χ(−1) p` and `i^{2a} = χ(−1)`. -/
theorem rootNumber_mul_rootNumber_inv {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    χ.rootNumber * χ⁻¹.rootNumber = 1 := by
  have hψ := ZMod.isPrimitive_stdAddChar p
  have hgg : gaussSum χ (ZMod.stdAddChar (N := p)) * gaussSum χ⁻¹ (ZMod.stdAddChar (N := p)) =
      χ (-1) * p := by
    rw [← mul_gaussSum_inv_eq_gaussSum χ⁻¹, mul_left_comm, gaussSum_mul_gaussSum_eq_card hχ hψ,
      MulChar.inv_apply', inv_neg_one, ZMod.card]
  have hinv : χ⁻¹ (-1) = χ (-1) := by rw [MulChar.inv_apply', inv_neg_one]
  have hpar : χ⁻¹.Even ↔ χ.Even := by
    show χ⁻¹ (-1) = 1 ↔ χ (-1) = 1
    rw [hinv]
  have hsq : (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (1 / 2 : ℂ) = p := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hp.out.ne_zero)]
    norm_num
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have key : ∀ a b c d : ℂ, a / c / d * (b / c / d) = a * b / (c * c) / (d * d) := by
    intro a b c d; ring
  unfold DirichletCharacter.rootNumber
  simp only [hpar]
  rw [key, hgg, hsq]
  by_cases he : χ.Even
  · rw [if_pos he, pow_zero, mul_one, div_one, (he : χ (-1) = 1), one_mul, div_self hp']
  · rw [if_neg he, pow_one, Complex.I_mul_I, χ.even_or_odd.resolve_left he, neg_one_mul, neg_div_neg_eq,
      div_one, div_self hp']

/-- With every real `χ ≠ 1` mod `p` of root number `1`, `∏_{χ ≠ 1} ε(χ) = 1`. -/
theorem prod_rootNumber (hsign : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ⁻¹ = χ → χ.rootNumber = 1) :
    ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), χ.rootNumber = 1 := by
  refine Finset.prod_involution (fun χ _ => χ⁻¹) (fun χ hχ => rootNumber_mul_rootNumber_inv p
    (Finset.ne_of_mem_erase hχ)) (fun χ hχ h1 hfix => h1 (hsign χ (Finset.ne_of_mem_erase hχ) hfix))
    (fun χ hχ => Finset.mem_erase.2 ⟨inv_ne_one.2 (Finset.ne_of_mem_erase hχ), Finset.mem_univ _⟩)
    (fun χ _ => inv_inv χ)

omit hp in
/-- `∏_{χ ≠ 1} f(χ⁻¹) = ∏_{χ ≠ 1} f(χ)`. -/
theorem prod_erase_inv (f : DirichletCharacter ℂ p → ℂ) :
    ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), f χ⁻¹ =
      ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p), f χ :=
  Finset.prod_nbij' (fun χ => χ⁻¹) (fun χ => χ⁻¹)
    (fun _ hχ => Finset.mem_erase.2 ⟨inv_ne_one.2 (Finset.ne_of_mem_erase hχ), Finset.mem_univ _⟩)
    (fun _ hχ => Finset.mem_erase.2 ⟨inv_ne_one.2 (Finset.ne_of_mem_erase hχ), Finset.mem_univ _⟩)
    (fun χ _ => inv_inv χ) (fun χ _ => inv_inv χ) (fun _ _ => rfl)

/-! ## Hecke's functional equation for `ℚ(ζ_p)` -/

/-- **Hecke's functional equation for `ℚ(ζ_p)`**, `p` an odd prime: if every real character `χ ≠ 1` mod `p` has root
number `1` (Gauss's sign of the quadratic Gauss sum), then for every continuation `g` of `(s − 1) ζ_{ℚ(ζ_p)}` the
completed `Λ(s) = |d|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} g(s)/(s − 1)` has `Λ(1 − s) = Λ(s)` off the integers. On the proof
path: `RH.NFExplicit.HeckeFE` at the cyclotomic fields, the open input of the von Koch route for number fields, from
Mathlib's functional equations of `ξ` and of the primitive `L(χ, s)`. -/
theorem completedDedekind_one_sub (hp2 : p ≠ 2)
    (hsign : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ⁻¹ = χ → χ.rootNumber = 1)
    (g : ℂ → ℂ) (hgd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField p ℚ) s)
    (s : ℂ) (hs : ∀ n : ℤ, s ≠ n) :
    completedDedekind (CyclotomicField p ℚ) g (1 - s) = completedDedekind (CyclotomicField p ℚ) g s := by
  have hs' : ∀ n : ℤ, 1 - s ≠ n := fun n h => hs (1 - n) (by push_cast; linear_combination -h)
  rw [completedDedekind_eq p hp2 g hgd hg hs', completedDedekind_eq p hp2 g hgd hg hs,
    completedRiemannZeta_one_sub]
  congr 1
  have hfe : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ p),
      (p : ℂ) ^ ((1 - s) / 2) * χ.completedLFunction (1 - s) =
        χ.rootNumber * ((p : ℂ) ^ (s / 2) * χ⁻¹.completedLFunction s) := by
    intro χ hχ
    rw [(isPrimitive_of_ne_one p (Finset.ne_of_mem_erase hχ)).completedLFunction_one_sub]
    have h5 : (p : ℂ) ^ ((1 - s) / 2) * (p : ℂ) ^ (s - 1 / 2) = (p : ℂ) ^ (s / 2) := by
      rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hp.out.ne_zero)]
      congr 1
      ring
    rw [← h5]
    ring
  rw [Finset.prod_congr rfl hfe, Finset.prod_mul_distrib, prod_rootNumber p hsign, one_mul,
    prod_erase_inv p (fun χ => (p : ℂ) ^ (s / 2) * χ.completedLFunction s)]

/-! ## Gauss's sign at `p = 3` and `p = 5` -/

/-- `e(k/n) = cos(2πk/n) + i sin(2πk/n)` for the standard additive character of `ℤ/n`. -/
theorem stdAddChar_natCast (n : ℕ) [NeZero n] (k : ℕ) :
    ZMod.stdAddChar ((k : ℕ) : ZMod n) =
      ((Real.cos (2 * Real.pi * k / n) : ℝ) : ℂ) + ((Real.sin (2 * Real.pi * k / n) : ℝ) : ℂ) * Complex.I := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((n : ℕ) : ℂ) =
      ((2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- `(n : ℂ)^{1/2} = √n`. -/
theorem natCast_cpow_half (n : ℕ) : (n : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt n : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  ring_nf

/-- `5` is prime, as a `Fact` for the characters mod `5`. -/
theorem fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

attribute [local instance] fact_prime_five

/-- **Gauss's sign at `p = 3`**: the nontrivial character mod `3` is odd with Gauss sum `e(1/3) − e(2/3) = i√3`, so
its root number is `1`. -/
theorem gaussSign_three :
    ∀ χ : DirichletCharacter ℂ 3, χ ≠ 1 → χ⁻¹ = χ → χ.rootNumber = 1 := by
  intro χ hχ _
  have hunits : ∀ a : (ZMod 3)ˣ, (a : ZMod 3) = 1 ∨ (a : ZMod 3) = 2 := by
    intro a
    have ha : (a : ZMod 3) ≠ 0 := a.ne_zero
    revert ha
    generalize (a : ZMod 3) = x
    revert x
    decide
  have h22 : χ 2 * χ 2 = 1 := by
    rw [← map_mul, show (2 : ZMod 3) * 2 = 1 by decide, map_one]
  have c2 : χ 2 = -1 := by
    rcases mul_self_eq_one_iff.1 h22 with h | h
    · exfalso
      refine hχ (MulChar.ext fun a => ?_)
      rcases hunits a with ha | ha
      · rw [ha, map_one, map_one]
      · rw [ha, h, MulChar.one_apply (IsUnit.of_mul_eq_one (a := (2 : ZMod 3)) 2 (by decide))]
    · exact h
  have hodd : ¬ χ.Even := by
    intro he
    have : χ (-1) = 1 := he
    rw [show (-1 : ZMod 3) = 2 by decide, c2] at this
    norm_num at this
  have hg : gaussSum χ (ZMod.stdAddChar (N := 3)) = ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [gaussSum, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have e1 := stdAddChar_natCast 3 1
    have e2 := stdAddChar_natCast 3 2
    simp only [Nat.cast_ofNat, Nat.cast_one] at e1 e2
    rw [MulChar.map_zero, MulChar.map_one, c2, e1, e2]
    have a1 : 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 := by ring
    have a2 : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
    rw [a1, a2, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    push_cast
    ring
  rw [DirichletCharacter.rootNumber, if_neg hodd, hg, pow_one, natCast_cpow_half]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  simp only [Nat.cast_ofNat]
  field_simp

/-- **Gauss's sign at `p = 5`**: the real nontrivial character mod `5` is even with Gauss sum
`e(1/5) − e(2/5) − e(3/5) + e(4/5) = √5`, so its root number is `1`. -/
theorem gaussSign_five :
    ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 → χ⁻¹ = χ → χ.rootNumber = 1 := by
  intro χ hχ hinv
  have hunits : ∀ a : (ZMod 5)ˣ, (a : ZMod 5) = 1 ∨ (a : ZMod 5) = 2 ∨ (a : ZMod 5) = 3 ∨ (a : ZMod 5) = 4 := by
    intro a
    have ha : (a : ZMod 5) ≠ 0 := a.ne_zero
    revert ha
    generalize (a : ZMod 5) = x
    revert x
    decide
  have hsq : ∀ x : ZMod 5, χ x * χ x = χ (x * x) := fun x => (map_mul χ x x).symm
  have h22 : χ 2 * χ 2 = 1 := by
    have : (χ⁻¹ * χ) 2 = χ 2 * χ 2 := by rw [hinv, MulChar.mul_apply]
    rw [← this, inv_mul_cancel, MulChar.one_apply (IsUnit.of_mul_eq_one (a := (2 : ZMod 5)) 3 (by decide))]
  have c4 : χ 4 = χ 2 * χ 2 := by rw [hsq, show (2 : ZMod 5) * 2 = 4 by decide]
  have c3 : χ 3 = χ 2 * χ 4 := by rw [← map_mul, show (2 : ZMod 5) * 4 = 3 by decide]
  have c2 : χ 2 = -1 := by
    rcases mul_self_eq_one_iff.1 h22 with h | h
    · exfalso
      refine hχ (MulChar.ext fun a => ?_)
      have h4 : χ 4 = 1 := by rw [c4, h, one_mul]
      have h3 : χ 3 = 1 := by rw [c3, h, h4, one_mul]
      have hu : ∀ x : ZMod 5, x = 2 ∨ x = 3 ∨ x = 4 → IsUnit x := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact IsUnit.of_mul_eq_one (a := (2 : ZMod 5)) 3 (by decide)
        · exact IsUnit.of_mul_eq_one (a := (3 : ZMod 5)) 2 (by decide)
        · exact IsUnit.of_mul_eq_one (a := (4 : ZMod 5)) 4 (by decide)
      rcases hunits a with ha | ha | ha | ha
      · rw [ha, map_one, map_one]
      · rw [ha, h, MulChar.one_apply (hu 2 (Or.inl rfl))]
      · rw [ha, h3, MulChar.one_apply (hu 3 (Or.inr (Or.inl rfl)))]
      · rw [ha, h4, MulChar.one_apply (hu 4 (Or.inr (Or.inr rfl)))]
    · exact h
  have c4' : χ 4 = 1 := by rw [c4, c2]; norm_num
  have c3' : χ 3 = -1 := by rw [c3, c2, c4']; norm_num
  have heven : χ.Even := by
    show χ (-1) = 1
    rw [show (-1 : ZMod 5) = 4 by decide, c4']
  have hg : gaussSum χ (ZMod.stdAddChar (N := 5)) = ((Real.sqrt 5 : ℝ) : ℂ) := by
    have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
    rw [gaussSum, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have e1 := stdAddChar_natCast 5 1
    have e2 := stdAddChar_natCast 5 2
    have e3 := stdAddChar_natCast 5 3
    have e4 := stdAddChar_natCast 5 4
    simp only [Nat.cast_ofNat, Nat.cast_one] at e1 e2 e3 e4
    rw [MulChar.map_zero, MulChar.map_one, c2, c3', c4', e1, e2, e3, e4]
    have a1 : 2 * Real.pi * 1 / 5 = 2 * (Real.pi / 5) := by ring
    have a2 : 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 := by ring
    have a3 : 2 * Real.pi * 3 / 5 = Real.pi / 5 + Real.pi := by ring
    have a4 : 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * (Real.pi / 5) := by ring
    rw [a1, a2, a3, a4, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_two_mul, Real.cos_pi_div_five]
    have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    push_cast
    linear_combination (1 / 4 : ℂ) * h5
  rw [DirichletCharacter.rootNumber, if_pos heven, hg, pow_zero, div_one, natCast_cpow_half]
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'
  push_cast
  exact div_self h5

/-- **Hecke's functional equation for `ℚ(ζ_3)`**, for every continuation of `(s − 1) ζ_{ℚ(ζ_3)}`. -/
theorem completedDedekind_one_sub_three (g : ℂ → ℂ) (hgd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField 3 ℚ) s)
    (s : ℂ) (hs : ∀ n : ℤ, s ≠ n) :
    completedDedekind (CyclotomicField 3 ℚ) g (1 - s) = completedDedekind (CyclotomicField 3 ℚ) g s :=
  completedDedekind_one_sub 3 (by norm_num) gaussSign_three g hgd hg s hs

/-- **Hecke's functional equation for `ℚ(ζ_5)`**, for every continuation of `(s − 1) ζ_{ℚ(ζ_5)}`. -/
theorem completedDedekind_one_sub_five (g : ℂ → ℂ) (hgd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField 5 ℚ) s)
    (s : ℂ) (hs : ∀ n : ℤ, s ≠ n) :
    completedDedekind (CyclotomicField 5 ℚ) g (1 - s) = completedDedekind (CyclotomicField 5 ℚ) g s :=
  completedDedekind_one_sub 5 (by norm_num) gaussSign_five g hgd hg s hs

/-! ## OpenAI's continuation -/

/-- **OpenAI's continuation of `ζ_{ℚ(ζ_p)}` satisfies Hecke's functional equation** under Gauss's sign at `p`: the
entire `g` of OpenAI's `dedekindZeta_criticalLine`, with its zeros in the strip on `Re s = ½`, has `Λ(1 − s) = Λ(s)` off
the integers. On the proof path: it puts OpenAI's ERH object and the completed Dedekind zeta function of the von Koch
route on one `g`. -/
theorem openai_continuation (hp2 : p ≠ 2)
    (hsign : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ⁻¹ = χ → χ.rootNumber = 1) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField p ℚ) s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, (∀ n : ℤ, s ≠ n) →
        completedDedekind (CyclotomicField p ℚ) g (1 - s) = completedDedekind (CyclotomicField p ℚ) g s := by
  obtain ⟨g, hgd, hg1, hg, hline⟩ := RH.OpenAIERH.dedekindZeta_criticalLine (CyclotomicField p ℚ)
  exact ⟨g, hgd, hg1, hg, hline, completedDedekind_one_sub p hp2 hsign g hgd hg⟩

/-- OpenAI's continuation at `ℚ(ζ_3)`: ERH and Hecke's functional equation on one `g`. -/
theorem openai_continuation_three :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField 3 ℚ) s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, (∀ n : ℤ, s ≠ n) →
        completedDedekind (CyclotomicField 3 ℚ) g (1 - s) = completedDedekind (CyclotomicField 3 ℚ) g s :=
  openai_continuation 3 (by norm_num) gaussSign_three

/-- OpenAI's continuation at `ℚ(ζ_5)`: ERH and Hecke's functional equation on one `g`. -/
theorem openai_continuation_five :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField 5 ℚ) s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, (∀ n : ℤ, s ≠ n) →
        completedDedekind (CyclotomicField 5 ℚ) g (1 - s) = completedDedekind (CyclotomicField 5 ℚ) g s :=
  openai_continuation 5 (by norm_num) gaussSign_five

end RH.CyclotomicStitch.FE
