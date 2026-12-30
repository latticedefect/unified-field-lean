import Mathlib
import Vendor.Whole.Dec30.TwinPrime.SelbergCubic

/-!
# Anderson's recursion with the nodes `±√ν`, and `Sel₃ = J · Sel₂ + 4 J̄³`

Tom, 2026-12-30: "Formalize Sel₃".

`Ψ` (`SelbergCubic.lean`) counts the cubics `(X − a)(X − β)(X − β^q)`, `β = b + c√ν`, against the nodes `∞, ±√ν`. Writing
`P₃ᴺ(D) = Σ_f χ(Res(f, X² − ν)) D(disc f)`, the mixed cubics are those with `χ(disc f) = −1`, so
`Ψ = C(4ν) (P₃ᴺ(C) − P₃ᴺ(Cχ))` (`Psi_mixed`). Anderson's argument with the node pair `±√ν` in place of `0, 1` gives
`(Cχ)(4ν) P₃ᴺ(Cχ) = P₃(Cχ)`, so `Ψ = P₃(C) + P₃(Cχ) = J · Sel₂` by `anderson_P3`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset Polynomial RH.TwinPrime.Anderson

namespace RH.TwinPrime.Selberg

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `Res(X³ + bX² + cX + d, X² − ν) = N(f(√ν)) = (bν + d)² − ν(ν + c)²`. -/
def RN (ν b c d : F) : F := (b * ν + d) ^ 2 - ν * (ν + c) ^ 2

/-- `P₃ᴺ(D) = Σ_f χ(Res(f, X² − ν)) D(disc f)`. -/
def P3N (ν : F) (D : MulChar F ℂ) : ℂ :=
  ∑ b, ∑ c, ∑ d, RH.TwinPrime.Octic.qc F (RN ν b c d) * D (disc3 b c d)

/-- A cubic with no root in `F` has a nonzero square discriminant. -/
theorem disc_sq_of_no_root (b c d : F) (hr : ∀ a : F, a ^ 3 + b * a ^ 2 + c * a + d ≠ 0) :
    ∃ δ : F, δ ≠ 0 ∧ disc3 b c d = δ ^ 2 := by
  obtain ⟨E, _, _, _, _, θ, hE, hθ, hθF⟩ :=
    exists_ext_root (Polynomial.C 1 * X ^ 3 + Polynomial.C b * X ^ 2 + Polynomial.C c * X +
      Polynomial.C d) (by rw [natDegree_cubic one_ne_zero]; norm_num)
      (by rw [natDegree_cubic one_ne_zero])
      (fun x hx => hr x (by simpa [IsRoot] using hx))
  rw [natDegree_cubic one_ne_zero] at hE
  simp only [map_add, map_mul, aeval_C, aeval_X, aeval_X_pow, map_one, one_mul] at hθ
  exact irred_disc_sq hE hθF hθ

theorem disc3_mixed (a s t : F) :
    disc3 (s - a) (t - a * s) (-(a * t)) = (a ^ 2 + s * a + t) ^ 2 * (s ^ 2 - 4 * t) := by
  unfold disc3; ring

/-- **The mixed cubics**: for `H` vanishing where `disc f = 0`,
`Σ_f (1 − χ(disc f)) H(f) = Σ_{a, s, t} (1 − χ(s² − 4t)) H((X − a)(X² + sX + t))`. -/
theorem sum_mixed (hF : ringChar F ≠ 2) (H : F → F → F → ℂ)
    (hH : ∀ b c d, disc3 b c d = 0 → H b c d = 0) :
    ∑ a, ∑ s, ∑ t, (1 - RH.TwinPrime.Octic.qc F (s ^ 2 - 4 * t)) *
        H (s - a) (t - a * s) (-(a * t)) =
      ∑ b, ∑ c, ∑ d, (1 - RH.TwinPrime.Octic.qc F (disc3 b c d)) * H b c d := by
  -- a quadratic with nonsquare discriminant has no root
  have hnoroot : ∀ s t x : F, ¬ IsSquare (s ^ 2 - 4 * t) → x ^ 2 + s * x + t ≠ 0 := by
    intro s t x hns h
    exact hns ⟨2 * x + s, by linear_combination -4 * h⟩
  -- `χ(x) ≠ 1` with `x ≠ 0` means `x` is not a square
  have hns_of : ∀ x : F, x ≠ 0 → RH.TwinPrime.Octic.qc F x ≠ 1 → ¬ IsSquare x := by
    rintro x hx h ⟨r, rfl⟩
    apply h
    rw [RH.TwinPrime.Octic.qc_apply, ← sq, quadraticChar_sq_one' (fun h0 => hx (by rw [h0, mul_zero]))]
    norm_num
  let G' : F × F × F → ℂ := fun x =>
    (1 - RH.TwinPrime.Octic.qc F (x.2.1 ^ 2 - 4 * x.2.2)) * H (x.2.1 - x.1) (x.2.2 - x.1 * x.2.1) (-(x.1 * x.2.2))
  let G : F × F × F → ℂ := fun f => (1 - RH.TwinPrime.Octic.qc F (disc3 f.1 f.2.1 f.2.2)) * H f.1 f.2.1 f.2.2
  -- on the support of `G'`
  have hsupp : ∀ x : F × F × F, G' x ≠ 0 →
      x.1 ^ 2 + x.2.1 * x.1 + x.2.2 ≠ 0 ∧ ¬ IsSquare (x.2.1 ^ 2 - 4 * x.2.2) := by
    rintro ⟨a, s, t⟩ hx
    simp only [G'] at hx
    have hH0 : H (s - a) (t - a * s) (-(a * t)) ≠ 0 := fun h => hx (by rw [h, mul_zero])
    have hd : disc3 (s - a) (t - a * s) (-(a * t)) ≠ 0 := fun h => hH0 (hH _ _ _ h)
    rw [disc3_mixed] at hd
    have hq1 : RH.TwinPrime.Octic.qc F (s ^ 2 - 4 * t) ≠ 1 := fun h => hx (by rw [h, sub_self, zero_mul])
    refine ⟨fun h => hd (by rw [h]; ring), hns_of _ (fun h => hd (by rw [h, mul_zero])) hq1⟩
  have key : ∑ x : F × F × F, G' x = ∑ f : F × F × F, G f := by
    refine Finset.sum_bij_ne_zero (fun x _ _ => (x.2.1 - x.1, x.2.2 - x.1 * x.2.1, -(x.1 * x.2.2)))
      (fun _ _ _ => mem_univ _) ?_ ?_ ?_
    · rintro ⟨a, s, t⟩ _ hx ⟨a', s', t'⟩ _ hx' h
      obtain ⟨-, hns⟩ := hsupp _ hx
      obtain ⟨-, hns'⟩ := hsupp _ hx'
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      -- `a'` is a root of `(X − a)(X² + sX + t)`
      have hroot : (a' - a) * (a' ^ 2 + s * a' + t) = 0 := by
        have e : (a' - a) * (a' ^ 2 + s * a' + t) =
            a' ^ 3 + (s - a) * a' ^ 2 + (t - a * s) * a' + -(a * t) := by ring
        rw [e, h1, h2, h3]; ring
      have haa : a' = a := sub_eq_zero.1 ((mul_eq_zero.1 hroot).resolve_right (hnoroot s t a' hns))
      subst haa
      have hs : s = s' := by linear_combination h1
      subst hs
      have ht : t = t' := by linear_combination h2
      rw [ht]
    · rintro ⟨b, c, d⟩ _ hf
      simp only [G] at hf
      have hH0 : H b c d ≠ 0 := fun h => hf (by rw [h, mul_zero])
      have hd : disc3 b c d ≠ 0 := fun h => hH0 (hH _ _ _ h)
      have hq1 : RH.TwinPrime.Octic.qc F (disc3 b c d) ≠ 1 := fun h => hf (by rw [h, sub_self, zero_mul])
      have hroot : ∃ a : F, a ^ 3 + b * a ^ 2 + c * a + d = 0 := by
        by_contra hno
        push Not at hno
        obtain ⟨δ, hδ0, hδ⟩ := disc_sq_of_no_root b c d hno
        exact hq1 (by rw [hδ, RH.TwinPrime.Octic.qc_apply, quadraticChar_sq_one' hδ0]; norm_num)
      obtain ⟨a, ha⟩ := hroot
      refine ⟨(a, b + a, c + a * (b + a)), mem_univ _, ?_, ?_⟩
      · have hf' : (b + a - a, c + a * (b + a) - a * (b + a), -(a * (c + a * (b + a)))) = (b, c, d) := by
          simp only [Prod.mk.injEq]
          exact ⟨by ring, by ring, by linear_combination -ha⟩
        simp only [G']
        rw [show b + a - a = b by ring, show c + a * (b + a) - a * (b + a) = c by ring,
          show -(a * (c + a * (b + a))) = d by linear_combination -ha]
        have hdm := disc3_mixed a (b + a) (c + a * (b + a))
        rw [show b + a - a = b by ring, show c + a * (b + a) - a * (b + a) = c by ring,
          show -(a * (c + a * (b + a))) = d by linear_combination -ha] at hdm
        have hha : a ^ 2 + (b + a) * a + (c + a * (b + a)) ≠ 0 := fun h => hd (by rw [hdm, h]; ring)
        rw [hdm, RH.TwinPrime.Octic.qc_apply, map_mul, quadraticChar_sq_one' hha, one_mul] at hq1
        rw [RH.TwinPrime.Octic.qc_apply]
        exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hq1)) hH0
      · simp only [Prod.mk.injEq]
        exact ⟨by ring, by ring, by linear_combination -ha⟩
    · rintro ⟨a, s, t⟩ _ hx
      obtain ⟨hha, -⟩ := hsupp _ hx
      simp only [G', G]
      rw [disc3_mixed, RH.TwinPrime.Octic.qc_apply, RH.TwinPrime.Octic.qc_apply, map_mul,
        quadraticChar_sq_one' hha, one_mul]
  have hL : ∑ a, ∑ s, ∑ t, (1 - RH.TwinPrime.Octic.qc F (s ^ 2 - 4 * t)) *
      H (s - a) (t - a * s) (-(a * t)) = ∑ x : F × F × F, G' x := by
    rw [Fintype.sum_prod_type]; exact sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
  have hR : ∑ f : F × F × F, G f = ∑ b, ∑ c, ∑ d, (1 - RH.TwinPrime.Octic.qc F (disc3 b c d)) * H b c d := by
    rw [Fintype.sum_prod_type]; exact sum_congr rfl fun b _ => by rw [Fintype.sum_prod_type]
  rw [hL, key, hR]

/-- **`Ψ` from the mixed cubics**: `Ψ = C(4ν) (P₃ᴺ(C) − P₃ᴺ(Cχ))`, `e = C²`. -/
theorem Psi_mixed (hF : ringChar F ≠ 2) {ν : F} (hν : ¬ IsSquare ν) (C : MulChar F ℂ) :
    Psi (C * C) ν = C (4 * ν) * (P3N ν C - P3N ν (C * RH.TwinPrime.Octic.qc F)) := by
  let H : F → F → F → ℂ := fun b c d => RH.TwinPrime.Octic.qc F (RN ν b c d) * C (disc3 b c d)
  have hH : ∀ b c d, disc3 b c d = 0 → H b c d = 0 := fun b c d h => by
    simp only [H, h, MulChar.map_zero, mul_zero]
  -- step A: the summand of `Ψ` is `C(4ν) H(Φ(a, b, c))`
  have hA : Psi (C * C) ν = C (4 * ν) * ∑ a, ∑ b, ∑ c,
      H (-2 * b - a) (b ^ 2 - ν * c ^ 2 + 2 * a * b) (-(a * (b ^ 2 - ν * c ^ 2))) := by
    rw [Psi, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [H]
    rw [show RN ν (-2 * b - a) (b ^ 2 - ν * c ^ 2 + 2 * a * b) (-(a * (b ^ 2 - ν * c ^ 2))) =
        (a ^ 2 - ν) * ((b ^ 2 + ν * c ^ 2 - ν) ^ 2 - 4 * ν * b ^ 2 * c ^ 2) by unfold RN; ring,
      show disc3 (-2 * b - a) (b ^ 2 - ν * c ^ 2 + 2 * a * b) (-(a * (b ^ 2 - ν * c ^ 2))) =
        ((b - a) ^ 2 - ν * c ^ 2) * ((b - a) ^ 2 - ν * c ^ 2) * (4 * ν * (c * c)) by unfold disc3; ring]
    simp only [map_mul, MulChar.mul_apply]
    ring
  -- step B: `(b, c) ↦ (s, t) = (−2b, b² − νc²)`, fibres of `1 − χ(s² − 4t)` points
  have hB : ∀ a : F, ∑ b, ∑ c,
      H (-2 * b - a) (b ^ 2 - ν * c ^ 2 + 2 * a * b) (-(a * (b ^ 2 - ν * c ^ 2))) =
      ∑ s, ∑ t, (1 - RH.TwinPrime.Octic.qc F (s ^ 2 - 4 * t)) * H (s - a) (t - a * s) (-(a * t)) := by
    intro a
    have := sum_pairsK hF hν (fun σ₁ σ₂ => H (-σ₁ - a) (σ₂ - a * (-σ₁)) (-(a * σ₂)))
    rw [show (∑ b, ∑ c, H (-2 * b - a) (b ^ 2 - ν * c ^ 2 + 2 * a * b) (-(a * (b ^ 2 - ν * c ^ 2)))) =
        ∑ v₀, ∑ v₁, H (-(2 * v₀) - a) (v₀ ^ 2 - ν * v₁ ^ 2 - a * (-(2 * v₀))) (-(a * (v₀ ^ 2 - ν * v₁ ^ 2)))
      from sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring_nf]
    rw [this]
    exact Fintype.sum_equiv (Equiv.neg F) _ _ fun σ₁ => sum_congr rfl fun σ₂ _ => by
      simp only [Equiv.neg_apply, neg_sq, neg_neg]
  -- steps C and D
  rw [hA, sum_congr rfl fun a _ => hB a, sum_mixed hF H hH]
  congr 1
  rw [P3N, P3N, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [H, MulChar.mul_apply]
  ring

/-! ## The extension `F(√ν)` and its Jacobi sums -/

/-- `F(√ν) = 𝔽_{q²}` with a square root `θ ∉ F` of `ν`. -/
theorem exists_sqrt_nu {ν : F} (hν : ¬ IsSquare ν) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra F K) (θ : K),
      Module.finrank F K = 2 ∧ θ ^ 2 = algebraMap F K ν ∧ ∀ a : F, algebraMap F K a ≠ θ := by
  obtain ⟨K, _, _, _, _, θ, hK, hθ, hθF⟩ :=
    exists_ext_root (Polynomial.C 1 * X ^ 2 + Polynomial.C 0 * X + Polynomial.C (-ν))
      (by rw [natDegree_quadratic one_ne_zero]) (by rw [natDegree_quadratic one_ne_zero]; norm_num)
      (fun x hx => hν ⟨x, by simp [IsRoot] at hx; linear_combination -hx⟩)
  rw [natDegree_quadratic one_ne_zero] at hK
  simp only [map_add, map_mul, aeval_C, aeval_X, aeval_X_pow, map_one, one_mul, map_zero, zero_mul,
    add_zero, map_neg] at hθ
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, θ, hK,
    by linear_combination hθ, hθF⟩

/-- **The fibre Gauss relation**: for `Φ` homogeneous of character `D ≠ 1` and `T` linear,
`Σ_w Φ(w) ψ(T w) = g(D) Σ_{T w = 1} Φ(w)`. -/
theorem fibre_gauss {W : Type} [Fintype W] [AddCommGroup W] [Module F W] (ψ : AddChar F ℂ)
    (T : W →ₗ[F] F) (D : MulChar F ℂ) (Φ : W → ℂ) (hD : D ≠ 1)
    (hΦ : ∀ s : F, s ≠ 0 → ∀ w, Φ (s • w) = D s * Φ w) :
    ∑ w, Φ w * ψ (T w) = gaussSum D ψ * ∑ w ∈ univ.filter (fun w => T w = 1), Φ w := by
  classical
  let S : F → ℂ := fun s => ∑ w ∈ univ.filter (fun w => T w = s), Φ w
  have hmul : ∀ t s : F, t ≠ 0 → S (t * s) = D t * S s := by
    intro t s ht
    simp only [S]
    rw [mul_sum]
    symm
    refine Finset.sum_bij (fun w _ => t • w) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [map_smul, hw, smul_eq_mul]
    · intro w _ w' _ h; exact smul_right_injective W ht h
    · intro w hw
      refine ⟨t⁻¹ • w, ?_, by simp only [smul_smul, mul_inv_cancel₀ ht, one_smul]⟩
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [map_smul, hw, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    · intro w _; exact (hΦ t ht w).symm
  have hscale : ∀ s, s ≠ 0 → S s = D s * S 1 := fun s hs => by rw [← hmul s 1 hs, mul_one]
  have hS0 : S 0 = 0 := eq_zero_of_scaling hD fun t ht => by rw [← hmul t 0 ht, mul_zero]
  rw [← sum_psi_scaling ψ D S hS0 hscale]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun w => T w) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun s _ => ?_
  simp only [S]
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [(mem_filter.1 hw).2]; ring

section Sqrt

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra F K]

/-- `J_KK(χ, C) = Σ_{Tr z + Tr w = 1} χ(N z) C(N w)`. -/
def jacKK (χ C : MulChar F ℂ) : ℂ :=
  ∑ p ∈ univ.filter (fun p : K × K => Algebra.trace F K p.1 + Algebra.trace F K p.2 = 1),
    χ (Algebra.norm F p.1) * C (Algebra.norm F p.2)

/-- **`J_KK = J(χ, χ, C, C)`** by Hasse–Davenport twice. -/
theorem jacKK_eq (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (χ C : MulChar F ℂ) (hK : Module.finrank F K = 2)
    (h : C * (χ * χ * C) ≠ 1) (hg : gaussSum (C * (χ * χ * C)) ψ ≠ 0) :
    jacKK (K := K) χ C = jac4 χ χ C C := by
  let T : K × K →ₗ[F] F := (Algebra.trace F K).comp (LinearMap.fst F K K) +
    (Algebra.trace F K).comp (LinearMap.snd F K K)
  have key := fibre_gauss ψ T (C * (χ * χ * C)) (fun p => χ (Algebra.norm F p.1) * C (Algebra.norm F p.2)) h
    (fun s hs p => by
      rw [Prod.smul_fst, Prod.smul_snd]
      simp only [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hK, map_pow, MulChar.mul_apply]
      ring)
  have e1 : ∑ p : K × K, χ (Algebra.norm F p.1) * C (Algebra.norm F p.2) * ψ (T p) =
      (-gaussSum χ ψ ^ 2) * (-gaussSum C ψ ^ 2) := by
    rw [← gauss_quad ψ hψ χ hK, ← gauss_quad ψ hψ C hK, sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      AddChar.map_add_eq_mul]
    ring
  have h4 := gauss_jac4 ψ χ χ C C h
  have hJ : ∑ w ∈ univ.filter (fun w : K × K => T w = 1),
      χ (Algebra.norm F w.1) * C (Algebra.norm F w.2) = jacKK (K := K) χ C := by
    unfold jacKK
    refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    simp [T]
  rw [e1, hJ] at key
  have : gaussSum (C * (χ * χ * C)) ψ * (jacKK (K := K) χ C - jac4 χ χ C C) = 0 := by
    linear_combination -key + h4
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hg)

/-- `J_KFF(χ, C) = Σ_{z, y} χ(N z) C(y) C(1 − Tr z − y)`. -/
def jacKFF (χ C : MulChar F ℂ) : ℂ :=
  ∑ z : K, ∑ y, χ (Algebra.norm F z) * C y * C (1 - Algebra.trace F K z - y)

/-- **`J_KFF = −J(χ, χ, C, C)`**. -/
theorem jacKFF_eq (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (χ C : MulChar F ℂ) (hK : Module.finrank F K = 2)
    (h : C * (χ * χ * C) ≠ 1) (hg : gaussSum (C * (χ * χ * C)) ψ ≠ 0) :
    jacKFF (K := K) χ C = -jac4 χ χ C C := by
  let T : K × F →ₗ[F] F := (Algebra.trace F K).comp (LinearMap.fst F K F) + LinearMap.snd F K F
  have key := gauss_param ψ T C (χ * χ * C) (fun p => χ (Algebra.norm F p.1) * C p.2)
    (by rw [show C * (χ * χ * C) = C * (χ * χ * C) from rfl]; exact h)
    (fun s hs p => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hK, map_mul, map_mul, map_pow]
      simp only [MulChar.mul_apply]; ring)
  have e1 : ∑ p : K × F, χ (Algebra.norm F p.1) * C p.2 * ψ (T p) = (-gaussSum χ ψ ^ 2) * gaussSum C ψ := by
    rw [← gauss_quad ψ hψ χ hK, gaussSum, sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      AddChar.map_add_eq_mul]
    ring
  have e2 : ∑ p : K × F, C (1 - T p) * (χ (Algebra.norm F p.1) * C p.2) = jacKFF (K := K) χ C := by
    rw [jacKFF, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    rw [show 1 - (Algebra.trace F K z + y) = 1 - Algebra.trace F K z - y by ring]
    ring
  rw [e1, e2] at key
  have h4 := gauss_jac4 ψ χ χ C C h
  have : gaussSum (C * (χ * χ * C)) ψ * (jacKFF (K := K) χ C + jac4 χ χ C C) = 0 := by
    linear_combination -key - h4
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left hg)

/-- **`Σ_{z ∈ K} C(1 − Tr z) (χC)(N z) = −J(χC, χC, C)`**. -/
theorem jacKF_eq (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (α C : MulChar F ℂ) (hK : Module.finrank F K = 2)
    (h : C * (α * α) ≠ 1) (hg : gaussSum (C * (α * α)) ψ ≠ 0) :
    ∑ z : K, C (1 - Algebra.trace F K z) * α (Algebra.norm F z) = -jac3 α α C := by
  have key := gauss_param ψ (Algebra.trace F K) C (α * α) (fun z => α (Algebra.norm F z)) h
    (fun s hs z => by
      rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hK, map_mul, map_pow, MulChar.mul_apply]
      ring)
  rw [gauss_quad ψ hψ α hK] at key
  have h3 := gauss_jac3 ψ α α C h
  have : gaussSum (C * (α * α)) ψ * (∑ z : K, C (1 - Algebra.trace F K z) * α (Algebra.norm F z) +
      jac3 α α C) = 0 := by
    linear_combination -key - h3
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left hg)

end Sqrt

/-! ## The three-node sums at `±√ν` and `Qᴺ` -/

/-- `Σ_t φ(t² − ν) = χ(ν) φ(ν) φ(−1) J(χ, φ)` for `φ ≠ 1`. -/
theorem sum_sq_shift (hF : ringChar F ≠ 2) (φ : MulChar F ℂ) (hφ : φ ≠ 1) {ν : F} (hν0 : ν ≠ 0) :
    ∑ t, φ (t ^ 2 - ν) = RH.TwinPrime.Octic.qc F ν * φ ν * φ (-1) *
      jacobiSum (RH.TwinPrime.Octic.qc F) φ := by
  rw [RH.TwinPrime.Octic.sum_sq_C hF (fun u => φ (u - ν))]
  simp only [add_mul, one_mul, sum_add_distrib]
  have h1 : ∑ u, φ (u - ν) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hφ]
    exact Fintype.sum_equiv (Equiv.subRight ν) _ _ fun u => rfl
  have hbij : Function.Bijective fun w : F => ν * w :=
    Finite.injective_iff_bijective.1 fun a b h => mul_left_cancel₀ hν0 h
  rw [h1, zero_add, jacobiSum, mul_sum]
  rw [← Fintype.sum_bijective _ hbij (fun w => RH.TwinPrime.Octic.qc F (ν * w) * φ (ν * w - ν)) _ fun w => rfl]
  refine sum_congr rfl fun w _ => ?_
  rw [show ν * w - ν = ν * (-1) * (1 - w) by ring, map_mul, map_mul, map_mul]
  ring

section SqrtNodes

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra F K]

/-- `θ^q = −θ` for `θ² = ν`, `θ ∉ F`. -/
theorem theta_frob {θ : K} {ν : F} (hθ2 : θ ^ 2 = algebraMap F K ν) (hθF : ∀ a : F, algebraMap F K a ≠ θ) :
    θ ^ Fintype.card F = -θ := by
  have hsq : (θ ^ Fintype.card F) ^ 2 = θ ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, hθ2, ← map_pow, FiniteField.pow_card]
  have hne : θ ^ Fintype.card F ≠ θ := fun h => by obtain ⟨x, hx⟩ := frob_fixed θ h; exact hθF x hx
  have : (θ ^ Fintype.card F - θ) * (θ ^ Fintype.card F + θ) = 0 := by linear_combination hsq
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne))

/-- `(x, y) ↦ x + yθ` is a bijection `F × F → K`. -/
theorem basis_bij (hK : Module.finrank F K = 2) {θ : K} (hθF : ∀ a : F, algebraMap F K a ≠ θ) :
    Function.Bijective fun p : F × F => algebraMap F K p.1 + algebraMap F K p.2 * θ := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only at h
    by_cases hy : y = y'
    · subst hy
      exact Prod.ext ((algebraMap F K).injective (by linear_combination h)) rfl
    · exfalso
      have hne : algebraMap F K y - algebraMap F K y' ≠ 0 :=
        sub_ne_zero.2 fun e => hy ((algebraMap F K).injective e)
      apply hθF ((x' - x) / (y - y'))
      rw [map_div₀, map_sub, map_sub, div_eq_iff hne]
      linear_combination -h
  · rw [Fintype.card_prod, RH.TwinPrime.HD.card_E (F := F) (E := K), hK, Nat.card_eq_fintype_card, sq]

/-- **The three-node sum at `θ, −θ, t`**: `Σ_{β, γ} α(N(g(θ))) C(g(t)) = α(N H'(θ)) C(H'(t)) Σ_z C(1 − Tr z) α(N z)`,
`H = (X² − ν)(X − t)`. -/
theorem sum3N (hF : ringChar F ≠ 2) (hK : Module.finrank F K = 2) {θ : K} {ν : F}
    (hθ2 : θ ^ 2 = algebraMap F K ν)
    (hθF : ∀ a : F, algebraMap F K a ≠ θ) (α C : MulChar F ℂ) (t : F) :
    ∑ β, ∑ γ, α ((ν + γ) ^ 2 - ν * β ^ 2) * C (t ^ 2 + β * t + γ) =
      α (-(4 * ν) * (t ^ 2 - ν)) * C (t ^ 2 - ν) *
        ∑ z : K, C (1 - Algebra.trace F K z) * α (Algebra.norm F z) := by
  set q := Fintype.card F with hq
  have hθq : θ ^ q = -θ := theta_frob hθ2 hθF
  have hθ0 : θ ≠ 0 := fun h => hθF 0 (by rw [map_zero, h])
  have htθ : θ - algebraMap F K t ≠ 0 := sub_ne_zero.2 (Ne.symm (hθF t))
  have htθ' : θ + algebraMap F K t ≠ 0 := fun h => hθF (-t) (by rw [map_neg]; linear_combination -h)
  have h2 : (2 : K) ≠ 0 := by
    have := (_root_.map_ne_zero (algebraMap F K)).2 (Ring.two_ne_zero hF); rwa [map_ofNat] at this
  set H : K := 2 * θ * (θ - algebraMap F K t) with hH
  have hH0 : H ≠ 0 := mul_ne_zero (mul_ne_zero h2 hθ0) htθ
  have hNH : Algebra.norm F H = -(4 * ν) * (t ^ 2 - ν) := by
    apply (algebraMap F K).injective
    rw [norm_two hK, ← hq]
    rw [show H ^ q = 2 * θ * (θ + algebraMap F K t) by
      show frob (F := F) H = _
      simp only [hH, map_mul, map_sub, map_ofNat, AlgHom.commutes, frob_apply, ← hq, hθq]; ring]
    simp only [hH, map_mul, map_neg, map_sub, map_pow, map_ofNat]
    rw [← hθ2]; ring
  have hNG : ∀ β γ : F, Algebra.norm F (algebraMap F K (ν + γ) + algebraMap F K β * θ) =
      (ν + γ) ^ 2 - ν * β ^ 2 := by
    intro β γ
    apply (algebraMap F K).injective
    rw [norm_two hK, ← hq]
    rw [show (algebraMap F K (ν + γ) + algebraMap F K β * θ) ^ q =
        algebraMap F K (ν + γ) - algebraMap F K β * θ by
      show frob (F := F) _ = _
      simp only [map_add, map_mul, AlgHom.commutes, frob_apply, ← hq, hθq]; ring]
    simp only [map_sub, map_mul, map_pow, map_add]
    rw [← hθ2]; ring
  -- the bijection `(β, γ) ↦ z = g(θ)/H`
  have hbij : Function.Bijective fun p : F × F => (algebraMap F K (ν + p.2) + algebraMap F K p.1 * θ) / H := by
    have hb := basis_bij hK hθF
    refine ⟨fun p p' h => ?_, fun z => ?_⟩
    · simp only at h
      have h' := (div_left_inj' hH0).1 h
      have : (ν + p.2, p.1) = (ν + p'.2, p'.1) := hb.1 (by simpa using h')
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.2 (add_left_cancel this.1)
    · obtain ⟨⟨x, y⟩, hxy⟩ := hb.2 (z * H)
      refine ⟨(y, x - ν), ?_⟩
      simp only at hxy ⊢
      rw [show ν + (x - ν) = x by ring, hxy]; field_simp
  rw [← Fintype.sum_prod_type' (fun β γ => α ((ν + γ) ^ 2 - ν * β ^ 2) * C (t ^ 2 + β * t + γ)), mul_sum]
  refine Fintype.sum_bijective _ hbij _ _ fun p => ?_
  obtain ⟨β, γ⟩ := p
  simp only
  -- the residues: `g(θ) = H z` and `g(t) = (t² − ν)(1 − Tr z)`
  set z := (algebraMap F K (ν + γ) + algebraMap F K β * θ) / H with hzdef
  have hz : algebraMap F K (ν + γ) + algebraMap F K β * θ = H * z := by rw [hzdef]; field_simp
  have htr : t ^ 2 + β * t + γ = (t ^ 2 - ν) * (1 - Algebra.trace F K z) := by
    apply (algebraMap F K).injective
    simp only [map_mul, map_sub, map_one]
    rw [trace_two hK, ← hq, hzdef, div_pow]
    rw [show (algebraMap F K (ν + γ) + algebraMap F K β * θ) ^ q =
        algebraMap F K (ν + γ) - algebraMap F K β * θ by
      show frob (F := F) _ = _
      simp only [map_add, map_mul, AlgHom.commutes, frob_apply, ← hq, hθq]; ring,
      show H ^ q = 2 * θ * (θ + algebraMap F K t) by
      show frob (F := F) H = _
      simp only [hH, map_mul, map_sub, map_ofNat, AlgHom.commutes, frob_apply, ← hq, hθq]; ring]
    simp only [hH, map_add, map_mul, map_pow, map_sub]
    rw [← hθ2]
    field_simp
    ring
  rw [← hNG β γ, hz, map_mul (Algebra.norm F) H z, hNH, htr, map_mul α, map_mul C]
  ring

end SqrtNodes

/-! ## Characters from `C⁴ = χ` -/

/-- The characters attached to an octic `C` with `C⁴ = χ`. -/
structure OcticFacts (C : MulChar F ℂ) : Prop where
  hχχ : RH.TwinPrime.Octic.qc F * RH.TwinPrime.Octic.qc F = 1
  hC1 : C ≠ 1
  hCC : C * C ≠ 1
  hC3 : C ^ 3 ≠ 1
  hχC : RH.TwinPrime.Octic.qc F * C ≠ 1
  hχ4 : RH.TwinPrime.Octic.qc F * (C * C) ≠ 1
  hC4' : C * C * (C * C) = RH.TwinPrime.Octic.qc F

theorem octicFacts (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = RH.TwinPrime.Octic.qc F) :
    OcticFacts C := by
  set χ := RH.TwinPrime.Octic.qc F with hχdef
  have hχ1 : χ ≠ 1 := qc_ne_one hF
  have hχχ : χ * χ = 1 := qc_mul_self
  have hC4' : C * C * (C * C) = χ := by rw [← hC4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hCC : C * C ≠ 1 := fun h => hχ1 (by rw [← hC4', h, one_mul])
  refine ⟨hχχ, fun h => hχ1 (by rw [← hC4, h, one_pow]), hCC, fun h => hCC (by
    have : C = χ := by rw [← hC4, pow_succ, h, one_mul]
    rw [this, hχχ]), fun h => hCC (by
    have : C = χ := by
      calc C = χ * χ * C := by rw [hχχ, one_mul]
        _ = χ * (χ * C) := mul_assoc _ _ _
        _ = χ := by rw [h, mul_one]
    rw [this, hχχ]), fun h => hχ1 (by
    have : C * C = χ := by
      calc C * C = χ * χ * (C * C) := by rw [hχχ, one_mul]
        _ = χ * (χ * (C * C)) := mul_assoc _ _ _
        _ = χ := by rw [h, mul_one]
    rw [← hC4', this, hχχ]), hC4'⟩

/-- `Qᴺ = Σ_g (χC)(Res(g, X² − ν)) (Cχ)(disc g)`. -/
def QN (ν : F) (C : MulChar F ℂ) : ℂ :=
  ∑ β, ∑ γ, (RH.TwinPrime.Octic.qc F * C) ((ν + γ) ^ 2 - ν * β ^ 2) *
    (C * RH.TwinPrime.Octic.qc F) (β ^ 2 - 4 * γ)

/-- **Anderson's `S₂` with the nodes `±√ν`**:
`C(−1) J(C, C) Qᴺ = −(χC)(−4ν) χ(ν) χ₄(ν) χ₄(−1) J(χ, χ₄) J(χC, χC, C)`, `χ₄ = χ C²`. -/
theorem QN_eq (hF : ringChar F ≠ 2) {ν : F} (hν : ¬ IsSquare ν) (C : MulChar F ℂ)
    (hC4 : C ^ 4 = RH.TwinPrime.Octic.qc F) :
    C (-1) * jacobiSum C C * QN ν C =
      -(RH.TwinPrime.Octic.qc F * C) (-(4 * ν)) *
        (RH.TwinPrime.Octic.qc F ν * (RH.TwinPrime.Octic.qc F * (C * C)) ν *
          (RH.TwinPrime.Octic.qc F * (C * C)) (-1) *
          jacobiSum (RH.TwinPrime.Octic.qc F) (RH.TwinPrime.Octic.qc F * (C * C))) *
        jac3 (RH.TwinPrime.Octic.qc F * C) (RH.TwinPrime.Octic.qc F * C) C := by
  set χ := RH.TwinPrime.Octic.qc F with hχdef
  have hO := octicFacts hF C hC4
  have hν0 : ν ≠ 0 := fun h => hν (h ▸ ⟨0, by ring⟩)
  obtain ⟨K, _, _, _, _, θ, hK, hθ2, hθF⟩ := exists_sqrt_nu hν
  have hC2 : C ^ 2 ≠ 1 := by rw [sq]; exact hO.hCC
  -- `C (χC)² = C³`
  have hC3' : C * ((χ * C) * (χ * C)) = C ^ 3 := by
    calc C * ((χ * C) * (χ * C)) = χ * χ * (C * (C * C)) := by ac_rfl
      _ = C ^ 3 := by rw [hO.hχχ, one_mul, pow_three]
  obtain ⟨ψ, hψ, hg⟩ := exists_psi (C * ((χ * C) * (χ * C))) (by rw [hC3']; exact hO.hC3)
  have hKF := jacKF_eq ψ hψ (χ * C) C hK (by rw [hC3']; exact hO.hC3) hg (K := K)
  -- swap through Dixon–Anderson for quadratics
  have h1 : C (-1) * jacobiSum C C * QN ν C =
      ∑ t, ∑ β, ∑ γ, (χ * C) ((ν + γ) ^ 2 - ν * β ^ 2) * C (t ^ 2 + β * t + γ) := by
    have hR : ∑ t, ∑ β, ∑ γ, (χ * C) ((ν + γ) ^ 2 - ν * β ^ 2) * C (t ^ 2 + β * t + γ) =
        ∑ β, ∑ γ, ∑ t, (χ * C) ((ν + γ) ^ 2 - ν * β ^ 2) * C (t ^ 2 + β * t + γ) := by
      rw [sum_comm]
      exact sum_congr rfl fun β _ => sum_comm
    rw [hR, QN, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun γ _ => ?_
    rw [← mul_sum, da2 hF C hC2 β γ]
    simp only [MulChar.mul_apply]
    ring
  rw [h1]
  simp_rw [sum3N hF hK hθ2 hθF (χ * C) C, hKF]
  rw [← sum_mul]
  have hφ : ∀ t : F, (χ * C) (-(4 * ν) * (t ^ 2 - ν)) * C (t ^ 2 - ν) =
      (χ * C) (-(4 * ν)) * (χ * (C * C)) (t ^ 2 - ν) := by
    intro t
    simp only [map_mul, MulChar.mul_apply]; ring
  rw [sum_congr rfl fun t _ => hφ t, ← mul_sum, sum_sq_shift hF (χ * (C * C)) hO.hχ4 hν0]
  ring

/-! ## The swap with the nodes `±√ν` -/

/-- `Iᴺ(g) = Σ_f χ(Res(f, X² − ν)) C(Res(f, g))`. -/
def I4N (ν : F) (C : MulChar F ℂ) (β γ : F) : ℂ :=
  ∑ b, ∑ c, ∑ d, RH.TwinPrime.Octic.qc F (RN ν b c d) * C (res b c d β γ)

/-- **The swap**: `C(−1) J₃(C) P₃ᴺ(Cχ) = Σ_g Iᴺ(g)`. -/
theorem P3N_swap (hF : ringChar F ≠ 2) (ν : F) (C : MulChar F ℂ) (hC : C ≠ 1) (hC3 : C ^ 3 ≠ 1) :
    C (-1) * J3 C * P3N ν (C * RH.TwinPrime.Octic.qc F) = ∑ β, ∑ γ, I4N ν C β γ := by
  have hpt : ∀ b c d, C (-1) * J3 C * (RH.TwinPrime.Octic.qc F (RN ν b c d) *
      (C * RH.TwinPrime.Octic.qc F) (disc3 b c d)) =
      ∑ β, ∑ γ, RH.TwinPrime.Octic.qc F (RN ν b c d) * C (res b c d β γ) := by
    intro b c d
    simp_rw [← mul_sum]
    rw [dixon_anderson hF C hC hC3 b c d, MulChar.mul_apply]
    ring
  calc C (-1) * J3 C * P3N ν (C * RH.TwinPrime.Octic.qc F)
      = ∑ b, ∑ c, ∑ d, ∑ β, ∑ γ, RH.TwinPrime.Octic.qc F (RN ν b c d) * C (res b c d β γ) := by
        rw [P3N, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun d _ => hpt b c d
    _ = ∑ β, ∑ γ, ∑ b, ∑ c, ∑ d, RH.TwinPrime.Octic.qc F (RN ν b c d) * C (res b c d β γ) := by
        have := Finset.sum_comm (s := (univ : Finset (F × F × F))) (t := (univ : Finset (F × F)))
          (f := fun p r => RH.TwinPrime.Octic.qc F (RN ν p.1 p.2.1 p.2.2) * C (res p.1 p.2.1 p.2.2 r.1 r.2))
        simpa only [Fintype.sum_prod_type] using this
    _ = ∑ β, ∑ γ, I4N ν C β γ := rfl

/-- Reparametrizing by `w = bν + d`: `RN(b, c, w − bν) = w² − ν(ν + c)²` does not depend on `b`. -/
theorem sum_bw (ν : F) (G : F → F → F → ℂ) :
    ∑ b, ∑ c, ∑ d, G b c d = ∑ c, ∑ w, ∑ b, G b c (w - b * ν) := by
  have h1 : ∑ b, ∑ c, ∑ d, G b c d = ∑ b, ∑ c, ∑ w, G b c (w - b * ν) :=
    sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
      Fintype.sum_equiv (Equiv.addRight (b * ν)) _ _ fun d => by
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [h1, sum_comm]
  exact sum_congr rfl fun c _ => sum_comm

/-- `Σ_{x, y} φ(x² − νy²) = 0` when `φ² ≠ 1`. -/
theorem sum_norm_form (φ : MulChar F ℂ) (hφ : φ * φ ≠ 1) (ν : F) :
    ∑ x, ∑ y, φ (x ^ 2 - ν * y ^ 2) = 0 := by
  apply eq_zero_of_scaling hφ
  intro t ht
  have hb : Function.Bijective fun x : F => t * x :=
    Finite.injective_iff_bijective.1 fun a b h => mul_left_cancel₀ ht h
  rw [mul_sum]
  refine (Fintype.sum_bijective _ hb _ _ fun x => ?_).symm
  rw [mul_sum]
  refine (Fintype.sum_bijective _ hb _ _ fun y => ?_)
  rw [show (t * x) ^ 2 - ν * (t * y) ^ 2 = t ^ 2 * (x ^ 2 - ν * y ^ 2) by ring, map_mul, map_pow,
    MulChar.mul_apply]
  ring

/-- **The swap sum at `g = X² − ν`** vanishes. -/
theorem I4N_N (ν : F) (C : MulChar F ℂ) (hφ : (RH.TwinPrime.Octic.qc F * C) * (RH.TwinPrime.Octic.qc F * C) ≠ 1) :
    I4N ν C 0 (-ν) = 0 := by
  rw [I4N, sum_bw ν]
  have hpt : ∀ c w b : F, RH.TwinPrime.Octic.qc F (RN ν b c (w - b * ν)) * C (res b c (w - b * ν) 0 (-ν)) =
      (RH.TwinPrime.Octic.qc F * C) (w ^ 2 - ν * (ν + c) ^ 2) := by
    intro c w b
    rw [show res b c (w - b * ν) 0 (-ν) = w ^ 2 - ν * (ν + c) ^ 2 by unfold res; ring,
      show RN ν b c (w - b * ν) = w ^ 2 - ν * (ν + c) ^ 2 by unfold RN; ring, MulChar.mul_apply]
  simp_rw [hpt]
  have hX : ∑ c, ∑ w, (RH.TwinPrime.Octic.qc F * C) (w ^ 2 - ν * (ν + c) ^ 2) = 0 := by
    rw [sum_comm]
    rw [show (∑ w, ∑ c, (RH.TwinPrime.Octic.qc F * C) (w ^ 2 - ν * (ν + c) ^ 2)) =
        ∑ w, ∑ y, (RH.TwinPrime.Octic.qc F * C) (w ^ 2 - ν * y ^ 2) from
      sum_congr rfl fun w _ => Fintype.sum_equiv (Equiv.addLeft ν) _ _ fun c => rfl]
    exact sum_norm_form _ hφ ν
  calc ∑ c, ∑ w, ∑ _b : F, (RH.TwinPrime.Octic.qc F * C) (w ^ 2 - ν * (ν + c) ^ 2)
      = ∑ c, ∑ w, (Fintype.card F : ℂ) * (RH.TwinPrime.Octic.qc F * C) (w ^ 2 - ν * (ν + c) ^ 2) := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
    _ = (Fintype.card F : ℂ) * ∑ c, ∑ w, (RH.TwinPrime.Octic.qc F * C) (w ^ 2 - ν * (ν + c) ^ 2) := by
        simp only [mul_sum]
    _ = 0 := by rw [hX, mul_zero]

/-- **The swap sum at a double root** vanishes. -/
theorem I4N_double {ν : F} (hν : ¬ IsSquare ν) (C : MulChar F ℂ) (hCC : C * C ≠ 1) (η : F) :
    I4N ν C (-(η + η)) (η * η) = 0 := by
  have hB : η ^ 2 - ν ≠ 0 := fun h => hν ⟨η, by linear_combination -h⟩
  rw [I4N, sum_bw ν]
  refine sum_eq_zero fun c _ => sum_eq_zero fun w _ => ?_
  have hpt : ∀ b : F, RH.TwinPrime.Octic.qc F (RN ν b c (w - b * ν)) * C (res b c (w - b * ν) (-(η + η)) (η * η)) =
      RH.TwinPrime.Octic.qc F (w ^ 2 - ν * (ν + c) ^ 2) * (C * C) (η ^ 3 + c * η + w + b * (η ^ 2 - ν)) := by
    intro b
    rw [res_cv, show RN ν b c (w - b * ν) = w ^ 2 - ν * (ν + c) ^ 2 by unfold RN; ring, MulChar.mul_apply,
      ← map_mul]
    congr 2; ring
  rw [sum_congr rfl fun b _ => hpt b, ← mul_sum]
  have hbij : Function.Bijective fun b : F => η ^ 3 + c * η + w + b * (η ^ 2 - ν) :=
    ⟨fun a b h => mul_right_cancel₀ hB (add_left_cancel h),
      fun u => ⟨(u - (η ^ 3 + c * η + w)) / (η ^ 2 - ν), by field_simp; ring⟩⟩
  rw [Fintype.sum_bijective _ hbij (fun b => (C * C) (η ^ 3 + c * η + w + b * (η ^ 2 - ν))) (fun u => (C * C) u)
    fun b => rfl, MulChar.sum_eq_zero_of_ne_one hCC, mul_zero]

/-- **Lagrange at four nodes** for a monic cubic: `Σᵢ f(pᵢ)/Π_{j ≠ i}(pᵢ − pⱼ) = 1`. -/
theorem lag4 {L : Type} [Field L] {p₁ p₂ p₃ p₄ : L} (h12 : p₁ - p₂ ≠ 0) (h13 : p₁ - p₃ ≠ 0)
    (h14 : p₁ - p₄ ≠ 0) (h23 : p₂ - p₃ ≠ 0) (h24 : p₂ - p₄ ≠ 0) (h34 : p₃ - p₄ ≠ 0) (b c d : L) :
    (p₁ ^ 3 + b * p₁ ^ 2 + c * p₁ + d) / ((p₁ - p₂) * (p₁ - p₃) * (p₁ - p₄)) +
      (p₂ ^ 3 + b * p₂ ^ 2 + c * p₂ + d) / ((p₂ - p₁) * (p₂ - p₃) * (p₂ - p₄)) +
      (p₃ ^ 3 + b * p₃ ^ 2 + c * p₃ + d) / ((p₃ - p₁) * (p₃ - p₂) * (p₃ - p₄)) +
      (p₄ ^ 3 + b * p₄ ^ 2 + c * p₄ + d) / ((p₄ - p₁) * (p₄ - p₂) * (p₄ - p₃)) = 1 := by
  have h21 : p₂ - p₁ ≠ 0 := fun h => h12 (by linear_combination -h)
  have h31 : p₃ - p₁ ≠ 0 := fun h => h13 (by linear_combination -h)
  have h41 : p₄ - p₁ ≠ 0 := fun h => h14 (by linear_combination -h)
  have h32 : p₃ - p₂ ≠ 0 := fun h => h23 (by linear_combination -h)
  have h42 : p₄ - p₂ ≠ 0 := fun h => h24 (by linear_combination -h)
  have h43 : p₄ - p₃ ≠ 0 := fun h => h34 (by linear_combination -h)
  field_simp
  ring

section SwapN

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra F K]

/-- `f(θ)` for `f = X³ + bX² + cX + d`, unreduced. -/
def fθ (θ : K) (b c d : F) : K := θ ^ 3 + algebraMap F K b * θ ^ 2 + algebraMap F K c * θ + algebraMap F K d

theorem fθ_frob {θ : K} {ν : F} (hθ2 : θ ^ 2 = algebraMap F K ν) (hθF : ∀ a : F, algebraMap F K a ≠ θ)
    (b c d : F) :
    (fθ θ b c d) ^ Fintype.card F = (-θ) ^ 3 + algebraMap F K b * (-θ) ^ 2 + algebraMap F K c * (-θ) +
      algebraMap F K d := by
  show frob (F := F) (fθ θ b c d) = _
  simp only [fθ, map_add, map_mul, map_pow, AlgHom.commutes, frob_apply, theta_frob hθ2 hθF]

theorem RN_norm (hK : Module.finrank F K = 2) {θ : K} {ν : F} (hθ2 : θ ^ 2 = algebraMap F K ν)
    (hθF : ∀ a : F, algebraMap F K a ≠ θ) (b c d : F) : RN ν b c d = Algebra.norm F (fθ θ b c d) := by
  apply (algebraMap F K).injective
  rw [norm_two hK, fθ_frob hθ2 hθF]
  rw [show fθ θ b c d * ((-θ) ^ 3 + algebraMap F K b * (-θ) ^ 2 + algebraMap F K c * (-θ) + algebraMap F K d) =
      (algebraMap F K b * θ ^ 2 + algebraMap F K d) ^ 2 - θ ^ 2 * (θ ^ 2 + algebraMap F K c) ^ 2 by
    unfold fθ; ring, hθ2]
  simp only [RN, map_sub, map_mul, map_pow, map_add]
  try ring

/-- **The swap sum, split `g`**, residues at `θ, −θ, η₁, η₂`. -/
theorem I4N_split (hF : ringChar F ≠ 2) (hK : Module.finrank F K = 2) {θ : K} {ν : F} (hν : ¬ IsSquare ν)
    (hθ2 : θ ^ 2 = algebraMap F K ν) (hθF : ∀ a : F, algebraMap F K a ≠ θ) (C : MulChar F ℂ)
    {η₁ η₂ : F} (h12 : η₁ ≠ η₂) :
    I4N ν C (-(η₁ + η₂)) (η₁ * η₂) =
      RH.TwinPrime.Octic.qc F (-(4 * ν) * ((η₁ ^ 2 - ν) * (η₂ ^ 2 - ν))) *
        C (-((η₁ ^ 2 - ν) * (η₂ ^ 2 - ν) * (η₁ - η₂) ^ 2)) * jacKFF (K := K) (RH.TwinPrime.Octic.qc F) C := by
  set q := Fintype.card F with hq
  have hθq : θ ^ q = -θ := theta_frob hθ2 hθF
  have hθ0 : θ ≠ 0 := fun h => hθF 0 (by rw [map_zero, h])
  have h2 : (2 : K) ≠ 0 := by
    have := (_root_.map_ne_zero (algebraMap F K)).2 (Ring.two_ne_zero hF); rwa [map_ofNat] at this
  have hB : ∀ η : F, η ^ 2 - ν ≠ 0 := fun η h => hν ⟨η, by linear_combination -h⟩
  have hθη : ∀ η : F, θ - algebraMap F K η ≠ 0 := fun η => sub_ne_zero.2 (Ne.symm (hθF η))
  have hθη' : ∀ η : F, -θ - algebraMap F K η ≠ 0 := fun η h =>
    hθF (-η) (by rw [map_neg]; linear_combination h)
  have h12' : algebraMap F K η₁ - algebraMap F K η₂ ≠ 0 :=
    sub_ne_zero.2 fun e => h12 ((algebraMap F K).injective e)
  set Hθ : K := 2 * θ * ((θ - algebraMap F K η₁) * (θ - algebraMap F K η₂)) with hHθ
  have hHθ0 : Hθ ≠ 0 := mul_ne_zero (mul_ne_zero h2 hθ0) (mul_ne_zero (hθη η₁) (hθη η₂))
  have hHθq : Hθ ^ q = 2 * (-θ) * ((-θ - algebraMap F K η₁) * (-θ - algebraMap F K η₂)) := by
    show frob (F := F) Hθ = _
    simp only [hHθ, map_mul, map_sub, map_ofNat, AlgHom.commutes, frob_apply, ← hq, hθq]
  set H₁ : F := (η₁ ^ 2 - ν) * (η₁ - η₂) with hH₁
  set H₂ : F := (η₂ ^ 2 - ν) * (η₂ - η₁) with hH₂
  have hH₂0 : H₂ ≠ 0 := mul_ne_zero (hB η₂) (sub_ne_zero.2 (Ne.symm h12))
  have hNH : Algebra.norm F Hθ = -(4 * ν) * ((η₁ ^ 2 - ν) * (η₂ ^ 2 - ν)) := by
    apply (algebraMap F K).injective
    rw [norm_two hK, ← hq, hHθq]
    simp only [hHθ, map_mul, map_neg, map_sub, map_pow, map_ofNat]
    rw [← hθ2]; ring
  -- Lagrange at `θ, −θ, η₁, η₂`
  have hlag : ∀ b c d, cv b c d η₁ = H₁ * (1 - Algebra.trace F K (fθ θ b c d / Hθ) - cv b c d η₂ / H₂) := by
    intro b c d
    have hH₁0 : H₁ ≠ 0 := mul_ne_zero (hB η₁) (sub_ne_zero.2 h12)
    set e₁ := algebraMap F K η₁
    set e₂ := algebraMap F K η₂
    have d1 : θ - -θ ≠ 0 := by rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero h2 hθ0
    have d2 : θ - e₁ ≠ 0 := hθη η₁
    have d3 : θ - e₂ ≠ 0 := hθη η₂
    have d4 : -θ - e₁ ≠ 0 := hθη' η₁
    have d5 : -θ - e₂ ≠ 0 := hθη' η₂
    have L := lag4 d1 d2 d3 d4 d5 h12' (algebraMap F K b) (algebraMap F K c) (algebraMap F K d)
    have hθH : Hθ = (θ - -θ) * (θ - e₁) * (θ - e₂) := by rw [hHθ]; ring
    have hθHq : Hθ ^ q = (-θ - θ) * (-θ - e₁) * (-θ - e₂) := by rw [hHθq]; ring
    have hH1 : algebraMap F K H₁ = (e₁ - θ) * (e₁ - -θ) * (e₁ - e₂) := by
      rw [hH₁, map_mul, map_sub, map_sub, map_pow, ← hθ2]; ring
    have hH2 : algebraMap F K H₂ = (e₂ - θ) * (e₂ - -θ) * (e₂ - e₁) := by
      rw [hH₂, map_mul, map_sub, map_sub, map_pow, ← hθ2]; ring
    have hc1 : algebraMap F K (cv b c d η₁) = e₁ ^ 3 + algebraMap F K b * e₁ ^ 2 + algebraMap F K c * e₁ +
        algebraMap F K d := by simp only [cv, map_add, map_mul, map_pow]; rfl
    have hc2 : algebraMap F K (cv b c d η₂) = e₂ ^ 3 + algebraMap F K b * e₂ ^ 2 + algebraMap F K c * e₂ +
        algebraMap F K d := by simp only [cv, map_add, map_mul, map_pow]; rfl
    have hH1K : algebraMap F K H₁ ≠ 0 := (_root_.map_ne_zero _).2 hH₁0
    apply (algebraMap F K).injective
    simp only [map_mul, map_sub, map_one, map_div₀]
    rw [trace_two hK, ← hq, div_pow, show fθ θ b c d ^ q = _ from fθ_frob hθ2 hθF b c d]
    have key : algebraMap F K (cv b c d η₁) / algebraMap F K H₁ =
        1 - (fθ θ b c d / Hθ + ((-θ) ^ 3 + algebraMap F K b * (-θ) ^ 2 + algebraMap F K c * (-θ) +
          algebraMap F K d) / Hθ ^ q) - algebraMap F K (cv b c d η₂) / algebraMap F K H₂ := by
      rw [hc1, hc2, hH1, hH2, hθHq, hθH]
      simp only [fθ]
      linear_combination L
    rw [← key]
    field_simp

  -- the bijection `f ↦ (z, y)`
  let e : F × F × F → K × F := fun p => (fθ θ p.1 p.2.1 p.2.2 / Hθ, cv p.1 p.2.1 p.2.2 η₂ / H₂)
  have hinj : Function.Injective e := by
    rintro ⟨b, c, d⟩ ⟨b', c', d'⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨h1, h2'⟩ := h
    have hf := (div_left_inj' hHθ0).1 h1
    have hc := (div_left_inj' hH₂0).1 h2'
    simp only [fθ, cv] at hf hc
    rw [hθ2, show θ ^ 3 = θ ^ 2 * θ by ring, hθ2] at hf
    have hb := basis_bij hK hθF
    have key : (b * ν + d, c) = (b' * ν + d', c') := hb.1 (by
      simp only [map_add, map_mul]; linear_combination hf)
    simp only [Prod.mk.injEq] at key
    obtain ⟨k1, k2⟩ := key
    subst k2
    have hbb : (b - b') * (η₂ ^ 2 - ν) = 0 := by linear_combination hc - k1
    have hb' : b = b' := sub_eq_zero.1 ((mul_eq_zero.1 hbb).resolve_right (hB η₂))
    subst hb'
    have hd : d = d' := by linear_combination k1
    rw [hd]
  have hbij : Function.Bijective e := by
    classical
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, RH.TwinPrime.HD.card_E (F := F) (E := K), hK,
      Nat.card_eq_fintype_card]
    ring
  have hpt : ∀ b c d, RH.TwinPrime.Octic.qc F (RN ν b c d) * C (res b c d (-(η₁ + η₂)) (η₁ * η₂)) =
      RH.TwinPrime.Octic.qc F (Algebra.norm F Hθ) * C (H₁ * H₂) *
        (RH.TwinPrime.Octic.qc F (Algebra.norm F (e (b, c, d)).1) * C (e (b, c, d)).2 *
          C (1 - Algebra.trace F K (e (b, c, d)).1 - (e (b, c, d)).2)) := by
    intro b c d
    simp only [e]
    set z := fθ θ b c d / Hθ with hz
    set y := cv b c d η₂ / H₂ with hy
    have hfz : fθ θ b c d = Hθ * z := by rw [hz]; field_simp
    have hcy : cv b c d η₂ = H₂ * y := by rw [hy]; field_simp
    rw [RN_norm hK hθ2 hθF, res_cv, show (η₁ ^ 3 + b * η₁ ^ 2 + c * η₁ + d) = cv b c d η₁ from rfl,
      show (η₂ ^ 3 + b * η₂ ^ 2 + c * η₂ + d) = cv b c d η₂ from rfl, hlag b c d, ← hz, ← hy, hcy, hfz,
      map_mul (Algebra.norm F)]
    simp only [map_mul]
    ring
  rw [I4N]
  rw [show (∑ b, ∑ c, ∑ d, RH.TwinPrime.Octic.qc F (RN ν b c d) * C (res b c d (-(η₁ + η₂)) (η₁ * η₂))) =
      ∑ p : F × F × F, RH.TwinPrime.Octic.qc F (Algebra.norm F Hθ) * C (H₁ * H₂) *
        (RH.TwinPrime.Octic.qc F (Algebra.norm F (e p).1) * C (e p).2 * C (1 - Algebra.trace F K (e p).1 - (e p).2)) by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => hpt b c d]
  rw [Fintype.sum_bijective _ hbij _
    (fun w : K × F => RH.TwinPrime.Octic.qc F (Algebra.norm F Hθ) * C (H₁ * H₂) *
      (RH.TwinPrime.Octic.qc F (Algebra.norm F w.1) * C w.2 * C (1 - Algebra.trace F K w.1 - w.2))) fun p => rfl]
  rw [← mul_sum, Fintype.sum_prod_type, jacKFF, hNH]
  congr 2
  rw [hH₁, hH₂]; ring_nf

/-- Every trace fibre of `K = F(√ν)` has `q` points. -/
theorem card_tr_fib (hF : ringChar F ≠ 2) (hK : Module.finrank F K = 2) (s : F) :
    (univ.filter fun z : K => Algebra.trace F K z = s).card = Fintype.card F := by
  classical
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have htr : ∀ a : F, Algebra.trace F K (algebraMap F K a) = 2 * a := fun a => by
    rw [Algebra.trace_algebraMap, hK]; simp [two_mul]
  have h1 : (univ.filter fun z : K => Algebra.trace F K z = 1).card = Fintype.card F := by
    have hc := card_trace_one (E := K) (F := F) (z₀ := algebraMap F K (1 / 2)) (by rw [htr]; field_simp)
    have hK2 : Fintype.card K = Fintype.card F * Fintype.card F := by
      rw [RH.TwinPrime.HD.card_E (F := F) (E := K), hK, Nat.card_eq_fintype_card, sq]
    rw [hK2] at hc
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hc
  rw [← h1]
  refine card_bij (fun z _ => z + algebraMap F K ((1 - s) / 2)) ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [map_add, hz, htr]; field_simp; ring
  · intro z _ w _ h; exact add_right_cancel h
  · intro w hw
    refine ⟨w - algebraMap F K ((1 - s) / 2), ?_, by ring⟩
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    rw [map_sub, hw, htr]; field_simp; ring

/-- The hyperplane `Tr z + Tr w = 1` in `K × K` has `q³` points. -/
theorem card_tr_plane (hF : ringChar F ≠ 2) (hK : Module.finrank F K = 2) :
    (univ.filter fun p : K × K => Algebra.trace F K p.1 + Algebra.trace F K p.2 = 1).card =
      Fintype.card F ^ 3 := by
  classical
  have hK2 : Fintype.card K = Fintype.card F * Fintype.card F := by
    rw [RH.TwinPrime.HD.card_E (F := F) (E := K), hK, Nat.card_eq_fintype_card, sq]
  rw [Finset.card_filter, Fintype.sum_prod_type, sum_comm]
  have : ∀ w : K, ∑ z : K, (if Algebra.trace F K z + Algebra.trace F K w = 1 then 1 else 0) =
      Fintype.card F := by
    intro w
    rw [← card_tr_fib hF hK (1 - Algebra.trace F K w), Finset.card_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : Algebra.trace F K z + Algebra.trace F K w = 1
    · rw [if_pos h, if_pos (by linear_combination h)]
    · rw [if_neg h, if_neg (fun h' => h (by linear_combination h'))]
  rw [sum_congr rfl fun w _ => this w, sum_const, card_univ, hK2, smul_eq_mul]
  ring

/-- **The swap sum, irreducible `g = (X − η)(X − η^q)`**, `η = x + yθ`, `g ≠ X² − ν`. -/
theorem I4N_irred (hF : ringChar F ≠ 2) (hK : Module.finrank F K = 2) {θ : K} {ν : F}
    (hθ2 : θ ^ 2 = algebraMap F K ν) (hθF : ∀ a : F, algebraMap F K a ≠ θ) (C : MulChar F ℂ)
    {x y : F} (hy : y ≠ 0) (hN : x ≠ 0 ∨ y ^ 2 ≠ 1) :
    I4N ν C (-(2 * x)) (x ^ 2 - ν * y ^ 2) =
      RH.TwinPrime.Octic.qc F (-(4 * ν) * ((ν + (x ^ 2 - ν * y ^ 2)) ^ 2 - ν * (-(2 * x)) ^ 2)) *
        C (-(((ν + (x ^ 2 - ν * y ^ 2)) ^ 2 - ν * (-(2 * x)) ^ 2) * (4 * ν * y ^ 2))) *
          jacKK (K := K) (RH.TwinPrime.Octic.qc F) C := by
  classical
  set q := Fintype.card F with hq
  have hθq : θ ^ q = -θ := theta_frob hθ2 hθF
  have hθ0 : θ ≠ 0 := fun h => hθF 0 (by rw [map_zero, h])
  have h2 : (2 : K) ≠ 0 := by
    have := (_root_.map_ne_zero (algebraMap F K)).2 (Ring.two_ne_zero hF); rwa [map_ofNat] at this
  have hb := basis_bij hK hθF
  set η : K := algebraMap F K x + algebraMap F K y * θ with hη
  set η' : K := algebraMap F K x - algebraMap F K y * θ with hη'
  have hηq : η ^ q = η' := by
    show frob (F := F) η = _
    simp only [hη, map_add, map_mul, AlgHom.commutes, frob_apply, ← hq, hθq, hη']; ring
  -- `θ ≠ ±η, ±η'`
  have hne : ∀ ε : F, ε ^ 2 = 1 → η ≠ algebraMap F K ε * θ ∧ η' ≠ algebraMap F K ε * θ := by
    intro ε hε
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hb.1 (a₁ := (x, y)) (a₂ := (0, ε)) (by simp only [map_zero, zero_add]; exact h)
      simp only [Prod.mk.injEq] at this
      rcases hN with hx | hyy
      · exact hx this.1
      · exact hyy (by rw [this.2, hε])
    · have := hb.1 (a₁ := (x, -y)) (a₂ := (0, ε)) (by
        simp only [map_zero, zero_add, map_neg]; rw [← h, hη']; ring)
      simp only [Prod.mk.injEq] at this
      rcases hN with hx | hyy
      · exact hx this.1
      · exact hyy (by rw [show y = -ε by linear_combination -this.2]; rw [neg_sq, hε])
  have hη'q : η' ^ q = η := by
    show frob (F := F) η' = _
    simp only [hη', map_sub, map_mul, AlgHom.commutes, frob_apply, ← hq, hθq, hη]; ring
  have d1 : θ - -θ ≠ 0 := by rw [sub_neg_eq_add, ← two_mul]; exact mul_ne_zero h2 hθ0
  have d2 : θ - η ≠ 0 := fun h => (hne 1 (by norm_num)).1 (by rw [map_one, one_mul]; linear_combination -h)
  have d3 : θ - η' ≠ 0 := fun h => (hne 1 (by norm_num)).2 (by rw [map_one, one_mul]; linear_combination -h)
  have d4 : -θ - η ≠ 0 := fun h => (hne (-1) (by norm_num)).1 (by
    rw [map_neg, map_one]; linear_combination -h)
  have d5 : -θ - η' ≠ 0 := fun h => (hne (-1) (by norm_num)).2 (by
    rw [map_neg, map_one]; linear_combination -h)
  have hyK : algebraMap F K y ≠ 0 := (_root_.map_ne_zero _).2 hy
  have d6 : η - η' ≠ 0 := by
    rw [hη, hη', show algebraMap F K x + algebraMap F K y * θ - (algebraMap F K x - algebraMap F K y * θ) =
      2 * algebraMap F K y * θ by ring]
    exact mul_ne_zero (mul_ne_zero h2 hyK) hθ0
  let fη : F → F → F → K := fun b c d =>
    η ^ 3 + algebraMap F K b * η ^ 2 + algebraMap F K c * η + algebraMap F K d
  have hfηq : ∀ b c d, (fη b c d) ^ q = η' ^ 3 + algebraMap F K b * η' ^ 2 + algebraMap F K c * η' +
      algebraMap F K d := by
    intro b c d
    show frob (F := F) (fη b c d) = _
    simp only [fη, map_add, map_mul, map_pow, AlgHom.commutes, frob_apply, ← hq, hηq]
  set Hθ : K := (θ - -θ) * (θ - η) * (θ - η') with hHθ
  set Hη : K := (η - θ) * (η - -θ) * (η - η') with hHη
  have hHθ0 : Hθ ≠ 0 := mul_ne_zero (mul_ne_zero d1 d2) d3
  have hHη0 : Hη ≠ 0 := mul_ne_zero (mul_ne_zero (fun h => d2 (by linear_combination -h))
    (fun h => d4 (by linear_combination -h))) d6
  have hHθq : Hθ ^ q = (-θ - θ) * (-θ - η) * (-θ - η') := by
    show frob (F := F) Hθ = _
    simp only [hHθ, map_mul, map_sub, map_neg, frob_apply, ← hq, hθq, hηq, hη'q]; ring
  have hHηq : Hη ^ q = (η' - θ) * (η' - -θ) * (η' - η) := by
    show frob (F := F) Hη = _
    simp only [hHη, map_mul, map_sub, map_neg, frob_apply, ← hq, hθq, hηq, hη'q]; ring
  -- the residues lie on `Tr z + Tr w = 1`
  have hlag : ∀ b c d, Algebra.trace F K (fθ θ b c d / Hθ) + Algebra.trace F K (fη b c d / Hη) = 1 := by
    intro b c d
    have L := lag4 d1 d2 d3 d4 d5 d6 (algebraMap F K b) (algebraMap F K c) (algebraMap F K d)
    apply (algebraMap F K).injective
    rw [map_add, map_one, trace_two hK, trace_two hK, ← hq, div_pow, div_pow,
      show fθ θ b c d ^ q = _ from fθ_frob hθ2 hθF b c d, hfηq, hHθq, hHηq]
    simp only [fθ, fη]
    linear_combination L
  -- `Res(f, g) = N(f(η))`
  have hres : ∀ b c d, res b c d (-(2 * x)) (x ^ 2 - ν * y ^ 2) = Algebra.norm F (fη b c d) := by
    intro b c d
    apply (algebraMap F K).injective
    rw [map_res, norm_two hK, ← hq, hfηq]
    rw [show algebraMap F K (-(2 * x)) = -(η + η') by rw [hη, hη']; simp only [map_neg, map_mul, map_ofNat]; ring,
      show algebraMap F K (x ^ 2 - ν * y ^ 2) = η * η' by
        rw [hη, hη']; simp only [map_sub, map_mul, map_pow]; rw [← hθ2]; ring,
      res_cv]
  -- the bijection onto the plane
  let e : F × F × F → K × K := fun p => (fθ θ p.1 p.2.1 p.2.2 / Hθ, fη p.1 p.2.1 p.2.2 / Hη)
  have hη2 : η ^ 2 - θ ^ 2 ≠ 0 := by
    rw [show η ^ 2 - θ ^ 2 = (η - θ) * (η - -θ) by ring]
    exact mul_ne_zero (fun h => d2 (by linear_combination -h)) (fun h => d4 (by linear_combination -h))
  have hinj : Function.Injective e := by
    rintro ⟨b, c, d⟩ ⟨b', c', d'⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨h1, h2'⟩ := h
    have hf := (div_left_inj' hHθ0).1 h1
    have hg := (div_left_inj' hHη0).1 h2'
    simp only [fθ, fη] at hf hg
    have hf' : algebraMap F K (b * ν + d) + algebraMap F K (ν + c) * θ =
        algebraMap F K (b' * ν + d') + algebraMap F K (ν + c') * θ := by
      simp only [map_add, map_mul]
      rw [← hθ2]
      linear_combination hf
    have key : (b * ν + d, ν + c) = (b' * ν + d', ν + c') := hb.1 hf'
    simp only [Prod.mk.injEq] at key
    obtain ⟨k1, k2⟩ := key
    have hcc : c = c' := add_left_cancel k2
    subst hcc
    have hbb : (algebraMap F K b - algebraMap F K b') * (η ^ 2 - θ ^ 2) = 0 := by
      have hk : algebraMap F K d - algebraMap F K d' = -(algebraMap F K b - algebraMap F K b') * θ ^ 2 := by
        rw [hθ2]; have := congrArg (algebraMap F K) k1; simp only [map_add, map_mul] at this
        linear_combination this
      linear_combination hg - hk
    have hb' : b = b' := (algebraMap F K).injective (sub_eq_zero.1 ((mul_eq_zero.1 hbb).resolve_right hη2))
    subst hb'
    have hd : d = d' := by linear_combination k1
    rw [hd]
  have himage : (univ : Finset (F × F × F)).image e =
      univ.filter fun p : K × K => Algebra.trace F K p.1 + Algebra.trace F K p.2 = 1 := by
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨⟨b, c, d⟩, -, rfl⟩ := mem_image.1 hw
      simp only [mem_filter, mem_univ, true_and]
      exact hlag b c d
    · rw [card_tr_plane hF hK, card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
        Fintype.card_prod]; ring_nf; exact le_refl _
  -- the norms of `H'(θ)` and `H'(η)`
  have hNθ : Algebra.norm F Hθ = -(4 * ν) * ((ν + (x ^ 2 - ν * y ^ 2)) ^ 2 - ν * (-(2 * x)) ^ 2) := by
    apply (algebraMap F K).injective
    rw [norm_two hK, ← hq, hHθq]
    simp only [hHθ, hη, hη', map_mul, map_neg, map_sub, map_add, map_pow, map_ofNat]
    rw [← hθ2]; ring
  have hNη : Algebra.norm F Hη = -(((ν + (x ^ 2 - ν * y ^ 2)) ^ 2 - ν * (-(2 * x)) ^ 2) * (4 * ν * y ^ 2)) := by
    apply (algebraMap F K).injective
    rw [norm_two hK, ← hq, hHηq]
    simp only [hHη, hη, hη', map_mul, map_neg, map_sub, map_add, map_pow, map_ofNat]
    rw [← hθ2]; ring
  -- the sum
  have hpt : ∀ b c d, RH.TwinPrime.Octic.qc F (RN ν b c d) * C (res b c d (-(2 * x)) (x ^ 2 - ν * y ^ 2)) =
      RH.TwinPrime.Octic.qc F (Algebra.norm F Hθ) * C (Algebra.norm F Hη) *
        (RH.TwinPrime.Octic.qc F (Algebra.norm F (e (b, c, d)).1) * C (Algebra.norm F (e (b, c, d)).2)) := by
    intro b c d
    simp only [e]
    set z := fθ θ b c d / Hθ with hz
    set w := fη b c d / Hη with hw
    have hfz : fθ θ b c d = Hθ * z := by rw [hz]; field_simp
    have hfw : fη b c d = Hη * w := by rw [hw]; field_simp
    rw [RN_norm hK hθ2 hθF, hres, hfz, hfw, map_mul (Algebra.norm F) Hθ z, map_mul (Algebra.norm F) Hη w,
      map_mul (RH.TwinPrime.Octic.qc F) (Algebra.norm F Hθ) (Algebra.norm F z),
      map_mul C (Algebra.norm F Hη) (Algebra.norm F w)]
    ring
  rw [I4N]
  rw [show (∑ b, ∑ c, ∑ d, RH.TwinPrime.Octic.qc F (RN ν b c d) * C (res b c d (-(2 * x)) (x ^ 2 - ν * y ^ 2))) =
      ∑ p : F × F × F, RH.TwinPrime.Octic.qc F (Algebra.norm F Hθ) * C (Algebra.norm F Hη) *
        (RH.TwinPrime.Octic.qc F (Algebra.norm F (e p).1) * C (Algebra.norm F (e p).2)) by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => hpt b c d]
  rw [← mul_sum, show (∑ p : F × F × F, RH.TwinPrime.Octic.qc F (Algebra.norm F (e p).1) *
      C (Algebra.norm F (e p).2)) = jacKK (K := K) (RH.TwinPrime.Octic.qc F) C by
    rw [jacKK, ← himage, sum_image fun a _ b _ h => hinj h], hNθ, hNη]

end SwapN

/-- **The swap sum with the nodes `±√ν`, every quadratic `g`**:
`Iᴺ(g) = C(−1) J(χ, χ, C, C) (χC)(Res(g, X² − ν)) (Cχ)(disc g)`. -/
theorem I4N_eq (hF : ringChar F ≠ 2) {ν : F} (hν : ¬ IsSquare ν) (C : MulChar F ℂ)
    (hC4 : C ^ 4 = RH.TwinPrime.Octic.qc F) (β γ : F) :
    I4N ν C β γ = C (-1) * jac4 (RH.TwinPrime.Octic.qc F) (RH.TwinPrime.Octic.qc F) C C *
      ((RH.TwinPrime.Octic.qc F * C) ((ν + γ) ^ 2 - ν * β ^ 2) *
        (C * RH.TwinPrime.Octic.qc F) (β ^ 2 - 4 * γ)) := by
  set χ := RH.TwinPrime.Octic.qc F with hχdef
  have hO := octicFacts hF C hC4
  have hν0 : ν ≠ 0 := fun h => hν (h ▸ ⟨0, by ring⟩)
  obtain ⟨K, _, _, _, _, θ, hK, hθ2, hθF⟩ := exists_sqrt_nu hν
  have hχν : χ ν = -1 := by
    rw [hχdef, RH.TwinPrime.Octic.qc_apply, quadraticChar_neg_one_iff_not_isSquare.2 hν]; norm_num
  have hCm : C (-1) * C (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have hχm : χ (-1) = 1 := by rw [hχdef, ← hO.hC4']; simp only [MulChar.mul_apply, hCm, one_mul]
  have hχ4 : χ 4 = 1 := by
    rw [hχdef, RH.TwinPrime.Octic.qc_apply, show (4 : F) = 2 ^ 2 by norm_num,
      quadraticChar_sq_one' (Ring.two_ne_zero hF)]; norm_num
  have hχsq : ∀ z : F, z ≠ 0 → χ (z ^ 2) = 1 := fun z hz => by
    rw [hχdef, RH.TwinPrime.Octic.qc_apply, quadraticChar_sq_one' hz]; norm_num
  have hCC' : C * (χ * χ * C) = C * C := by rw [hO.hχχ, one_mul]
  obtain ⟨ψ, hψ, hg⟩ := exists_psi (C * (χ * χ * C)) (by rw [hCC']; exact hO.hCC)
  by_cases hr : ∃ η, η ^ 2 + β * η + γ = 0
  · obtain ⟨η₁, h1⟩ := hr
    obtain ⟨η₂, rfl, rfl⟩ : ∃ η₂, β = -(η₁ + η₂) ∧ γ = η₁ * η₂ :=
      ⟨-β - η₁, by ring, by linear_combination h1⟩
    by_cases h12 : η₁ = η₂
    · subst h12
      rw [I4N_double hν C hO.hCC η₁, show (-(η₁ + η₁)) ^ 2 - 4 * (η₁ * η₁) = 0 by ring, MulChar.map_zero]
      ring
    · rw [I4N_split hF hK hν hθ2 hθF C h12, jacKFF_eq ψ hψ χ C hK (by rw [hCC']; exact hO.hCC) hg]
      have hΔ : η₁ - η₂ ≠ 0 := sub_ne_zero.2 h12
      rw [show (ν + η₁ * η₂) ^ 2 - ν * (-(η₁ + η₂)) ^ 2 = (η₁ ^ 2 - ν) * (η₂ ^ 2 - ν) by ring,
        show (-(η₁ + η₂)) ^ 2 - 4 * (η₁ * η₂) = (η₁ - η₂) ^ 2 by ring]
      rw [show -(4 * ν) * ((η₁ ^ 2 - ν) * (η₂ ^ 2 - ν)) = (-1) * 4 * ν * ((η₁ ^ 2 - ν) * (η₂ ^ 2 - ν)) by ring,
        show -((η₁ ^ 2 - ν) * (η₂ ^ 2 - ν) * (η₁ - η₂) ^ 2) =
        (-1) * ((η₁ ^ 2 - ν) * (η₂ ^ 2 - ν)) * (η₁ - η₂) ^ 2 by ring]
      simp only [← hχdef, MulChar.mul_apply, map_mul, hχm, hχ4, hχν, hχsq _ hΔ]
      ring
  · push Not at hr
    -- `β² − 4γ` is a nonsquare
    have hns : ¬ IsSquare (β ^ 2 - 4 * γ) := by
      rintro ⟨r, hr'⟩
      apply hr ((r - β) / 2)
      have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
      field_simp
      linear_combination -hr'
    have hD0 : β ^ 2 - 4 * γ ≠ 0 := fun h => hns (h ▸ ⟨0, by ring⟩)
    have hsq : IsSquare ((β ^ 2 - 4 * γ) * ν) := by
      rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hD0 hν0), map_mul,
        quadraticChar_neg_one_iff_not_isSquare.2 hns, quadraticChar_neg_one_iff_not_isSquare.2 hν]
      norm_num
    obtain ⟨s, hs⟩ := hsq
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    obtain ⟨x, y, hy, rfl, rfl⟩ : ∃ x y : F, y ≠ 0 ∧ β = -(2 * x) ∧ γ = x ^ 2 - ν * y ^ 2 := by
      refine ⟨-β / 2, s / (2 * ν), ?_, by field_simp, ?_⟩
      · intro h0
        have : s = 0 := by
          have := (div_eq_zero_iff.1 h0)
          rcases this with h | h
          · exact h
          · exact absurd h (mul_ne_zero h2 hν0)
        rw [this, mul_zero] at hs
        exact mul_ne_zero hD0 hν0 hs
      · field_simp
        linear_combination -hs
    by_cases hNN : x = 0 ∧ y ^ 2 = 1
    · obtain ⟨hx, hyy⟩ := hNN
      subst hx
      rw [show -(2 * (0 : F)) = 0 by ring, show (0 : F) ^ 2 - ν * y ^ 2 = -ν by rw [hyy]; ring,
        I4N_N ν C (by rw [show (χ * C) * (χ * C) = χ * χ * (C * C) by ac_rfl, hO.hχχ, one_mul]; exact hO.hCC)]
      rw [show (ν + -ν) ^ 2 - ν * (0 : F) ^ 2 = 0 by ring, MulChar.map_zero]
      ring
    · have hN : x ≠ 0 ∨ y ^ 2 ≠ 1 := by
        by_contra h; push Not at h; exact hNN h
      rw [I4N_irred hF hK hθ2 hθF C hy hN, jacKK_eq ψ hψ χ C hK (by rw [hCC']; exact hO.hCC) hg]
      rw [show (-(2 * x)) ^ 2 - 4 * (x ^ 2 - ν * y ^ 2) = 4 * ν * y ^ 2 by ring]
      set R := (ν + (x ^ 2 - ν * y ^ 2)) ^ 2 - ν * (-(2 * x)) ^ 2
      rw [show -(4 * ν) * R = (-1) * 4 * ν * R by ring,
        show -(R * (4 * ν * y ^ 2)) = (-1) * R * (4 * ν * y ^ 2) by ring]
      simp only [← hχdef, MulChar.mul_apply, map_mul, hχm, hχ4, hχν, hχsq y hy]
      ring

/-! ## Assembly -/

/-- **Anderson with the nodes `±√ν` against Anderson with `0, 1`**: `(Cχ)(4ν) P₃ᴺ(Cχ) = P₃(Cχ)`. -/
theorem P3N_eval (hF : ringChar F ≠ 2) {ν : F} (hν : ¬ IsSquare ν) (C : MulChar F ℂ)
    (hC4 : C ^ 4 = RH.TwinPrime.Octic.qc F) :
    (C * RH.TwinPrime.Octic.qc F) (4 * ν) * P3N ν (C * RH.TwinPrime.Octic.qc F) =
      P3 (C * RH.TwinPrime.Octic.qc F) := by
  set χ := RH.TwinPrime.Octic.qc F with hχdef
  have hO := octicFacts hF C hC4
  have hν0 : ν ≠ 0 := fun h => hν (h ▸ ⟨0, by ring⟩)
  set χ₄ := χ * (C * C) with hχ₄
  set J4 := jac4 χ χ C C
  set j3 := jac3 (χ * C) (χ * C) C
  -- the two swaps
  have hA : C (-1) * J3 C * P3N ν (C * χ) = C (-1) * J4 * QN ν C := by
    rw [P3N_swap hF ν C hO.hC1 hO.hC3, QN, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun γ _ => by rw [I4N_eq hF hν C hC4 β γ]
  have hB : C (-1) * J3 C * P3 (C * χ) = C (-1) * J4 * S2 (χ * C) (χ * C) (C * χ) := by
    rw [P3_swap hF C hO.hC1 hO.hC3, S2, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun γ _ => ?_
    rw [I4_eq hF C hO.hχC hO.hχ4 (by rw [← mul_assoc, hO.hχχ, one_mul]; exact hO.hCC) β γ, map_mul]
    try ring
  have hQ := QN_eq hF hν C hC4
  have hS := S2_eq hF (χ * C) (χ * C) C hO.hχC hO.hχC (by rw [sq]; exact hO.hCC)
  rw [show χ * C * C = χ₄ by rw [hχ₄, mul_assoc]] at hS
  -- `J(χ₄, χ₄) χ₄(4) = J(χ₄, χ)`
  have hdup : jacobiSum χ₄ χ₄ * χ₄ 4 = jacobiSum χ₄ χ := by
    rw [RH.TwinPrime.Octic.jacobi_dup hF χ₄ hO.hχ4, MulChar.inv_apply', mul_comm _ (χ₄ 4), ← mul_assoc,
      ← map_mul]
    have h4 : (4 : F) * 4⁻¹ = 1 := by
      have : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero (Ring.two_ne_zero hF) (Ring.two_ne_zero hF)
      exact mul_inv_cancel₀ this
    rw [h4, map_one, one_mul]
  have hcomm : jacobiSum χ χ₄ = jacobiSum χ₄ χ := jacobiSum_comm _ _
  -- the characters
  have hCm : C (-1) * C (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have hχν : χ ν = -1 := by
    rw [hχdef, RH.TwinPrime.Octic.qc_apply, quadraticChar_neg_one_iff_not_isSquare.2 hν]; norm_num
  have hχm : χ (-1) = 1 := by rw [hχdef, ← hO.hC4']; simp only [MulChar.mul_apply, hCm, one_mul]
  have hχ4' : χ 4 = 1 := by
    rw [hχdef, RH.TwinPrime.Octic.qc_apply, show (4 : F) = 2 ^ 2 by norm_num,
      quadraticChar_sq_one' (Ring.two_ne_zero hF)]; norm_num
  have hC44 : C 4 * C 4 * (C 4 * C 4) = 1 := by
    have := congrArg (fun φ : MulChar F ℂ => φ 4) hO.hC4'
    simp only [MulChar.mul_apply] at this; rw [this, ← hχdef, hχ4']
  have hCν4 : C ν * C ν * (C ν * C ν) = -1 := by
    have := congrArg (fun φ : MulChar F ℂ => φ ν) hO.hC4'
    simp only [MulChar.mul_apply] at this; rw [this, ← hχdef, hχν]
  have hchar : (C * χ) (4 * ν) * (-(χ * C) (-(4 * ν)) * χ ν * χ₄ ν * χ₄ (-1)) * χ₄ 4 = C (-1) := by
    rw [show -(4 * ν) = (-1) * 4 * ν by ring]
    simp only [hχ₄, MulChar.mul_apply, map_mul, hχm, hχν, hχ4']
    linear_combination (-(C (-1) * C (-1) * C (-1)) * (C 4 * C 4 * (C 4 * C 4))) * hCν4 +
      (C (-1) * C (-1) * C (-1)) * hC44 + C (-1) * hCm
  -- nonvanishing
  obtain ⟨ψ, hψ, hg⟩ := exists_psi C hO.hC1
  have hg2 : gaussSum (C * C) ψ ≠ 0 := by
    obtain ⟨ψ', hψ', -⟩ := exists_psi C hO.hC1
    exact gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hO.hCC
      (AddChar.IsPrimitive.of_ne_one hψ)
  have hJ3 : J3 C ≠ 0 := by
    intro h
    have := gauss_cube ψ C hO.hC3
    rw [h, mul_zero] at this
    exact hg (pow_eq_zero_iff (by norm_num) |>.1 this)
  have hJCC : jacobiSum C C ≠ 0 := by
    intro h
    have := jacobiSum_mul_nontrivial hO.hCC ψ
    rw [h, mul_zero] at this
    exact hg (mul_self_eq_zero.1 this.symm)
  have hc : C (-1) ≠ 0 := left_ne_zero_of_mul_eq_one hCm
  have hχ44 : χ₄ 4 ≠ 0 := by
    have : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero (Ring.two_ne_zero hF) (Ring.two_ne_zero hF)
    refine left_ne_zero_of_mul_eq_one (b := χ₄ 4⁻¹) ?_
    rw [← map_mul, mul_inv_cancel₀ this, map_one]
  -- combine
  have key : C (-1) * χ₄ 4 * J3 C * jacobiSum C C *
      ((C * χ) (4 * ν) * P3N ν (C * χ) - P3 (C * χ)) = 0 := by
    linear_combination (C * χ) (4 * ν) * χ₄ 4 * jacobiSum C C * hA +
      (C * χ) (4 * ν) * χ₄ 4 * J4 * hQ - χ₄ 4 * jacobiSum C C * hB - χ₄ 4 * J4 * hS +
      J4 * j3 * jacobiSum χ χ₄ * hchar + J4 * j3 * C (-1) * hcomm - J4 * j3 * C (-1) * hdup
  have := (mul_eq_zero.1 key).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hχ44) hJ3) hJCC)
  exact sub_eq_zero.1 this

/-- **`Ψ = J · (P₂(C) + P₂(Cχ))`**, `J = J(χ₄, χ)`. -/
theorem Psi_eq_J (hF : ringChar F ≠ 2) {ν : F} (hν : ¬ IsSquare ν) (C : MulChar F ℂ)
    (hC4 : C ^ 4 = RH.TwinPrime.Octic.qc F) :
    Psi (C * C) ν = jacobiSum (RH.TwinPrime.Octic.qc F * (C * C)) (RH.TwinPrime.Octic.qc F) *
      (P2 C + P2 (C * RH.TwinPrime.Octic.qc F)) := by
  set χ := RH.TwinPrime.Octic.qc F with hχdef
  have hO := octicFacts hF C hC4
  have hC4' : (C * χ) ^ 4 = χ := by
    rw [mul_pow, hC4, show χ ^ 4 = (χ * χ) * (χ * χ) by simp only [pow_succ, pow_zero, one_mul, mul_assoc],
      hO.hχχ, one_mul, mul_one]
  have hCχχ : C * χ * χ = C := by rw [mul_assoc, hO.hχχ, mul_one]
  have e1 := P3N_eval hF hν C hC4
  have e2 := P3N_eval hF hν (C * χ) hC4'
  rw [hCχχ] at e2
  have hχν : χ ν = -1 := by
    rw [hχdef, RH.TwinPrime.Octic.qc_apply, quadraticChar_neg_one_iff_not_isSquare.2 hν]; norm_num
  have hχ4 : χ 4 = 1 := by
    rw [hχdef, RH.TwinPrime.Octic.qc_apply, show (4 : F) = 2 ^ 2 by norm_num,
      quadraticChar_sq_one' (Ring.two_ne_zero hF)]; norm_num
  have hsign : (C * χ) (4 * ν) = -C (4 * ν) := by
    rw [MulChar.mul_apply, map_mul χ, hχ4, hχν]; ring
  rw [hsign] at e1
  have hJ : jacobiSum (χ * ((C * χ) * (C * χ))) χ = jacobiSum (χ * (C * C)) χ := by
    rw [show (C * χ) * (C * χ) = C * C * (χ * χ) by ac_rfl, hO.hχχ, mul_one]
  have a1 := anderson_P3 hF C hC4
  have a2 := anderson_P3 hF (C * χ) hC4'
  rw [hJ] at a2
  rw [Psi_mixed hF hν C]
  simp only [← hχdef] at e1 e2 a1 a2 ⊢
  linear_combination e2 + e1 + a1 + a2

/-- The quadratic Selberg sum `Sel₂ = Σ_{a, b} χ(a(1 − a) b(1 − b)) e(a − b)`. -/
def Sel2 (e : MulChar F ℂ) : ℂ :=
  ∑ a, ∑ b, RH.TwinPrime.Octic.qc F (a * (1 - a) * (b * (1 - b))) * e (a - b)

/-- **`Sel₂ = P₂(C) + P₂(Cχ)`**. -/
theorem Sel2_eq (hF : ringChar F ≠ 2) (C : MulChar F ℂ) :
    Sel2 (C * C) = P2 C + P2 (C * RH.TwinPrime.Octic.qc F) := by
  set χ := RH.TwinPrime.Octic.qc F with hχdef
  have hP : P2 C + P2 (C * χ) = ∑ σ₁, ∑ σ₂, (1 + χ (σ₁ ^ 2 - 4 * σ₂)) *
      (χ σ₂ * χ (1 - σ₁ + σ₂) * C (σ₁ ^ 2 - 4 * σ₂)) := by
    rw [P2, P2, ← sum_add_distrib]
    refine Fintype.sum_equiv (Equiv.neg F) _ _ fun β => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun γ _ => ?_
    simp only [Equiv.neg_apply, neg_sq, MulChar.mul_apply, ← hχdef]
    rw [show 1 + β + γ = 1 - -β + γ by ring]
    ring
  rw [hP, ← sum_pairs hF (fun σ₁ σ₂ => χ σ₂ * χ (1 - σ₁ + σ₂) * C (σ₁ ^ 2 - 4 * σ₂)), Sel2]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← map_mul χ, show a * b * (1 - (a + b) + a * b) = a * (1 - a) * (b * (1 - b)) by ring,
    show (a + b) ^ 2 - 4 * (a * b) = (a - b) * (a - b) by ring, map_mul C, MulChar.mul_apply]

/-- **The cubic Selberg recursion**: for an octic `C` with `C⁴ = χ` and `e = C²`,
`Sel₃ = J(χ₄, χ) · Sel₂ + 2 J(e, e)² (J(e, e) + J(e, χ))`. -/
theorem selberg_recursion (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = RH.TwinPrime.Octic.qc F) :
    Sel3 (C * C) = jacobiSum (RH.TwinPrime.Octic.qc F * (C * C)) (RH.TwinPrime.Octic.qc F) * Sel2 (C * C) +
      2 * jacobiSum (C * C) (C * C) ^ 2 *
        (jacobiSum (C * C) (C * C) + jacobiSum (C * C) (RH.TwinPrime.Octic.qc F)) := by
  have hO := octicFacts hF C hC4
  obtain ⟨ν, hν⟩ := FiniteField.exists_nonsquare hF
  have hCm : (C * C) (-1) = 1 := by rw [MulChar.mul_apply, ← map_mul, neg_one_mul, neg_neg, map_one]
  have hee : C * C * (C * C) = RH.TwinPrime.Octic.qc F := hO.hC4'
  have h := Sel3_sub_Psi hF hν (C * C) hO.hCC hee hCm
  rw [Psi_eq_J hF hν C hC4, ← Sel2_eq hF C] at h
  linear_combination h

/-- **`Sel₃ = J · Sel₂ + 4 J̄³`** when `2` is a square (as for `q ≡ 1 mod 8`), `J̄ = J(χ̄₄, χ)`, `χ̄₄ = C²`. -/
theorem selberg_cubic (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = RH.TwinPrime.Octic.qc F)
    (h2 : IsSquare (2 : F)) :
    Sel3 (C * C) = jacobiSum (RH.TwinPrime.Octic.qc F * (C * C)) (RH.TwinPrime.Octic.qc F) * Sel2 (C * C) +
      4 * jacobiSum (C * C) (RH.TwinPrime.Octic.qc F) ^ 3 := by
  have hO := octicFacts hF C hC4
  have hJ : jacobiSum (C * C) (C * C) = jacobiSum (C * C) (RH.TwinPrime.Octic.qc F) := by
    obtain ⟨r, hr⟩ := h2
    have hr0 : r ≠ 0 := fun h => Ring.two_ne_zero hF (by rw [hr, h, mul_zero])
    have h4 : (4 : F)⁻¹ = r⁻¹ ^ 4 := by
      rw [show (4 : F) = 2 * 2 by norm_num, hr]; field_simp
    have hval : (C * C) (r⁻¹ ^ 4) = 1 := by
      rw [MulChar.mul_apply, map_pow, show C r⁻¹ ^ 4 * C r⁻¹ ^ 4 = (C ^ 4) r⁻¹ * (C ^ 4) r⁻¹ by
        rw [MulChar.pow_apply' C (by norm_num : (4 : ℕ) ≠ 0)], hC4, RH.TwinPrime.Octic.qc_apply,
        ← Int.cast_mul, ← sq, quadraticChar_sq_one (inv_ne_zero hr0), Int.cast_one]
    rw [RH.TwinPrime.Octic.jacobi_dup hF (C * C) hO.hCC, MulChar.inv_apply', h4, hval, one_mul]
  rw [selberg_recursion hF C hC4, hJ]
  ring

end RH.TwinPrime.Selberg
