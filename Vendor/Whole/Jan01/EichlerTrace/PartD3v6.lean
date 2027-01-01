import Vendor.Whole.Jan01.EichlerTrace.PartD3v5

/-!
# Part D3v6: **the idelic Picard group** `K^× \ Ẑ / (Ẑ ∩ x Λ̂^× x⁻¹) ≃ Pic(O_e)`

For `x ∈ X_f`: `θ = (c' + α₀)/f`, `2c' = f t − s` (`t = e mod 2`), is a root of `X² − tX + n` in `O_x` with
`K ∩ O_x = ℤ + ℤθ` (`gen_mem_of_gen`, `mem_span_gen_of_conductor`), so the data `Dat` hold. The map
`(a, b) ↦ [Z_{(a, b)}]` from the primitive reduced forms, `Z` the idele of local generators of `(a, k + ω)`
(`latFam`, `glue`), is a bijection onto `picQuot` (`mk_eq_iff`, `span_mul_aI_eq_iff`, `aI_latFam`, `exists_rep`,
`isInv_aI`), and Part D4's `Φ` is a bijection from the same forms onto `Pic(ℤ[ω]) ≅ Pic(O_e)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3v

open RH.EichlerTrace.D4 RH.EichlerTrace.D3

variable {a b : ℚ}

theorem natCast_ne_zero_KQ {t n : ℤ} {m : ℕ} (hm : m ≠ 0) : (m : KQ t n) ≠ 0 := fun h => by
  have := congrArg QuadraticAlgebra.re h
  simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_zero, Nat.cast_eq_zero] at this
  exact hm this

/-- **The data from `x ∈ X_f`.** -/
theorem exists_dat {p : ℕ} [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) {s m : ℤ} (hs : s ^ 2 < 4 * m) {α₀ : ℍ[ℚ, a, b]}
    (hα₀ : IsQuadraticDatum s m α₀) (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e)
    (he4 : e % 4 = 0 ∨ e % 4 = 3) {x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} (hx : x ∈ condSet Λ α₀ f) :
    ∃ θ : ℍ[ℚ, a, b], Dat (tE e) (nE e) Λ α₀ x θ := by
  have hO := QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛ.isOrder x
  have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  obtain ⟨c, hc⟩ := exists_gen_of_conductor hO hs hα₀ hx.1 hf hx.2
  have hpar := rescale_parity s m f e hN
  set c' : ℤ := -((s - f * tE e) / 2) with hc'
  have hpar' : (s - f * tE e) % 2 = 0 := hpar
  have h2c : (2 * c' : ℚ) = f * tE e - s := by
    have := two_mul_half_of_even hpar'
    rw [hc']; push_cast; push_cast at this; linarith
  have hE := tn_spec e he4
  have hE' : (e : ℚ) = 4 * nE e - tE e ^ 2 := by exact_mod_cast hE
  have hN' : 4 * (m : ℚ) - s ^ 2 = f * f * e := by exact_mod_cast hN
  set θ : ℍ[ℚ, a, b] := ((c' : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α₀ with hθ
  obtain ⟨hnrd, htrd⟩ := nrd_trd_span hs hα₀ ((c' : ℚ) / f) (1 / (f : ℚ))
  have hT : (tE e : ℚ) = trd θ := by
    rw [htrd]; field_simp; linarith
  have hM : (nE e : ℚ) = nrd θ := by
    rw [hnrd]; field_simp
    have h2 : (c' : ℚ) = (f * tE e - s) / 2 := by linarith
    rw [h2]
    linear_combination (-(f : ℚ) ^ 2 / 4) * hE' + (-(1 / 4 : ℚ)) * hN'
  have hθO : θ ∈ Submodule.conjByFiniteIdele Λ x := gen_mem_of_gen hO hs hα₀ hf hc ⟨_, hT⟩ ⟨_, hM⟩
  have hsq := sq_of_datum hα₀
  have hθsq : θ * θ = (-(nE e : ℚ)) • (1 : ℍ[ℚ, a, b]) + (tE e : ℚ) • θ := by
    have key : θ * θ - ((-(nE e : ℚ)) • (1 : ℍ[ℚ, a, b]) + (tE e : ℚ) • θ) =
        (((c' : ℚ) / f) ^ 2 - (1 / (f : ℚ)) ^ 2 * m + nE e - tE e * ((c' : ℚ) / f)) • (1 : ℍ[ℚ, a, b]) +
          (2 * ((c' : ℚ) / f) * (1 / (f : ℚ)) + (1 / (f : ℚ)) ^ 2 * s - tE e * (1 / (f : ℚ))) • α₀ := by
      simp only [hθ, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hsq]
      module
    have hA : ((c' : ℚ) / f) ^ 2 - (1 / (f : ℚ)) ^ 2 * m + nE e - tE e * ((c' : ℚ) / f) = 0 := by
      field_simp
      have h2 : (c' : ℚ) = (f * tE e - s) / 2 := by linarith
      rw [h2]
      linear_combination (-(f : ℚ) ^ 2 / 4) * hE' + (-(1 / 4 : ℚ)) * hN'
    have hB : 2 * ((c' : ℚ) / f) * (1 / (f : ℚ)) + (1 / (f : ℚ)) ^ 2 * s - tE e * (1 / (f : ℚ)) = 0 := by
      field_simp; linarith
    rw [hA, hB, zero_smul, zero_smul, add_zero] at key
    exact sub_eq_zero.1 key
  have hθQ : ¬ ∃ q : ℚ, θ = q • (1 : ℍ[ℚ, a, b]) := by
    rintro ⟨q, hq⟩
    have h := (coords_eq hs hα₀ (A := (c' : ℚ) / f) (B := 1 / (f : ℚ)) (A' := q) (B' := 0) (by
      rw [← hθ, hq, zero_smul, add_zero])).2
    simp [hf'] at h
  have hB0 : (1 / (f : ℚ)) ≠ 0 := one_div_ne_zero hf'
  refine ⟨θ, ⟨hΛ.isOrder, hdef.1.ne, hdef.2.1.ne, hθsq, hθO, hθQ,
    mem_span_gen_of_conductor hO hs hα₀ hf hx.2 hθO,
    fun w y => (centralizer_rescale w _ _ hB0 α₀ y).symm, fun y => ?_⟩⟩
  rw [hθ]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, add_right_inj]
  constructor
  · intro h; rw [h]
  · intro h
    exact smul_right_injective ℍ[ℚ, a, b] hB0 h

section Main

variable {t n : ℤ} [hF : Fact (0 < 4 * n - t ^ 2)] {Λ : Submodule ℤ ℍ[ℚ, a, b]} {α₀ : ℍ[ℚ, a, b]}
  {x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} {θ : ℍ[ℚ, a, b]}

theorem unit_conv (G G' : KQ t n) {x1 x2 : Ord t n} (hx1 : j x1 ≠ 0) :
    (j x1 * G)⁻¹ * (j x2 * G') = G⁻¹ * ((j x2 * (j x1)⁻¹) * G') := by
  rw [mul_inv]; ring

theorem exists_x12 (μ : KQ t n) (hμ : μ ≠ 0) :
    ∃ x1 x2 : Ord t n, x1 ≠ 0 ∧ x2 ≠ 0 ∧ j x2 * (j x1)⁻¹ = μ := by
  obtain ⟨x2, hx2⟩ := exists_j_of_forall (κ := (dd μ : KQ t n) * μ) fun w => IntAt_dd_mul μ
  have hd : (dd μ : KQ t n) ≠ 0 := natCast_ne_zero_KQ (dd_ne_zero μ)
  refine ⟨(dd μ : Ord t n), x2, fun h => hd (by rw [← map_natCast j, h, map_zero]), fun h => ?_, ?_⟩
  · rw [h, map_zero] at hx2; exact mul_ne_zero hd hμ hx2.symm
  · rw [hx2, map_natCast, mul_comm, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- The bijection from the primitive reduced forms. -/
theorem picQuot_equiv_primSet (D : Dat t n Λ α₀ x θ) (e : ℕ) (hE : (e : ℤ) = 4 * n - t ^ 2) :
    Nonempty (picQuot Λ α₀ x ≃ ClassGroup (Ord t n)) := by
  classical
  have hpd := fun y : primSet e => prim_data hE y.2
  choose kk cc hpos hb hc hg hred hk using hpd
  have hfam : ∀ y : primSet e, IsFam (latFam (t := t) (n := n) (y.1.1 : ℤ) (kk y) (cc y)) :=
    fun y => isFam_latFam (hpos y).ne'
  have hlat : ∀ y : primSet e, aI (latFam (t := t) (n := n) (y.1.1 : ℤ) (kk y) (cc y)) =
      lat t n y.1.1 (kOf t y.1.2) := fun y => by
    rw [hk y]; exact aI_latFam (hpos y).ne' (hc y) (hg y)
  choose Zy hZy hRep using fun y => glue D (hfam y)
  let F : primSet e → picQuot Λ α₀ x := fun y =>
    DoubleCoset.mk ((Kdiag α₀).subgroupOf (Zc α₀)) (stabZ Λ α₀ x) ⟨Zy y, hZy y⟩
  have hinj : Function.Injective F := by
    intro y y' h
    obtain ⟨μ, hμ, hU⟩ := (mk_eq_iff D (hfam y) (hfam y') (Z := ⟨Zy y, hZy y⟩) (Z' := ⟨Zy y', hZy y'⟩)
      (hRep y) (hRep y')).1 h
    obtain ⟨x1, x2, hx1, hx2, hμe⟩ := exists_x12 μ hμ
    have heq := (span_mul_aI_eq_iff (hfam y) (hfam y') hx1 hx2).2 fun w => by
      rw [unit_conv _ _ (j_ne_zero hx1), hμe]; exact hU w
    rw [hlat, hlat] at heq
    apply Φ_injective (t := t) (n := n) e hE
    unfold Φ
    exact (cls_eq_iff _ _).2 ⟨x1, x2, hx1, hx2, heq⟩
  have hsurj : Function.Surjective F := by
    intro q
    induction q using Quotient.inductionOn with
    | h z =>
    obtain ⟨g, hgf, Z, hZ, hzZ⟩ := exists_rep D z
    obtain ⟨y, hy⟩ := Φ_surjective (t := t) (n := n) e hE (cls (aI g) (isInv_aI hgf))
    unfold Φ at hy
    obtain ⟨x1, x2, hx1, hx2, heq⟩ := (cls_eq_iff _ _).1 hy
    rw [← hlat] at heq
    have hU := (span_mul_aI_eq_iff (hfam y) hgf hx1 hx2).1 heq
    refine ⟨y, ?_⟩
    show F y = DoubleCoset.mk ((Kdiag α₀).subgroupOf (Zc α₀)) (stabZ Λ α₀ x) z
    rw [hzZ]
    refine (mk_eq_iff D (hfam y) hgf (Z := ⟨Zy y, hZy y⟩) (hRep y) hZ).2
      ⟨j x2 * (j x1)⁻¹, mul_ne_zero (j_ne_zero hx2) (inv_ne_zero (j_ne_zero hx1)), fun w => ?_⟩
    rw [← unit_conv _ _ (j_ne_zero hx1)]; exact hU w
  exact ⟨(Equiv.ofBijective F ⟨hinj, hsurj⟩).symm.trans
    (Equiv.ofBijective (Φ (t := t) (n := n) e hE) ⟨Φ_injective e hE, Φ_surjective e hE⟩)⟩

end Main

end RH.EichlerTrace.D3v

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

/-- **The idelic Picard group.** `K^× \ Ẑ / (Ẑ ∩ x Λ̂^× x⁻¹) ≃ Pic(O_e)` for `x ∈ X_f`. -/
theorem picQuot_equiv' {p : ℕ} [Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) {s m : ℤ} (hs : s ^ 2 < 4 * m) {α₀ : ℍ[ℚ, a, b]}
    (hα₀ : IsQuadraticDatum s m α₀) (f e : ℕ) (hf : 0 < f) (hN : 4 * m - s ^ 2 = f * f * e)
    (he4 : e % 4 = 0 ∨ e % 4 = 3) (hpe : ¬ p ^ 2 ∣ e) (hsplit : eulerSym p (-(e : ℤ)) ≠ 1)
    {x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} (hx : x ∈ condSet Λ α₀ f) :
    Nonempty (picQuot Λ α₀ x ≃ ClassGroup (quadOrder e)) := by
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; simp at hN; nlinarith
    · exact h
  have hE := tn_spec e he4
  haveI : Fact (0 < 4 * nE e - tE e ^ 2) := ⟨by rw [← hE]; exact_mod_cast he0⟩
  obtain ⟨θ, D⟩ := RH.EichlerTrace.D3v.exists_dat hdef Λ hΛ hs hα₀ f e hf hN he4 hx
  obtain ⟨E⟩ := RH.EichlerTrace.D3v.picQuot_equiv_primSet D e hE
  exact ⟨E.trans (ClassGroup.mulEquiv (ordEquiv e he0 he4)).toEquiv⟩

end RH.EichlerTrace.D3
