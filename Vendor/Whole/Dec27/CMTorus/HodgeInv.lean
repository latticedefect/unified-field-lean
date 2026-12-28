import Vendor.Whole.Dec27.CMTorus.HodgeStep

/-!
# The first fundamental theorem for `SL₂`, and the Hodge classes of `Eⁿ` at every shape

* **`pol`**: for old indices `J`, `αₙ E(α_J) − |J| βₙ α_J` is a highest-weight vector of weight `|J| − 1`: it is
  `D_{j₀ n} α_{J'} − α_{j₀} (αₙ E(α_{J'}) − |J'| βₙ α_{J'})`.
* **`fft_cov`**: in `Λ n = ⋀(ℂ² ⊗ ℂⁿ)`, if `F y = 0` and `H y = k y` then `y ∈ span(α_I) · ℂ[D]`. By induction on `n`
  over `y = y₀ + αₙ y₁ + βₙ y₂ + αₙβₙ y₃`.
* **`fft`**: **every `sl₂`-invariant of `⋀(ℂ² ⊗ ℂⁿ)` is a polynomial in the `Dᵢⱼ`** (the case `k = 0`).
* **`hodge_noncm`**: off the corners every Hodge class of `Eⁿ` is a rational combination of products of the `Dᵢⱼ`.
  The Hodge class is `sl₂`-invariant (`sl2_kills`), hence a polynomial in the `D`s (`fft`), of degree `p` by the
  grading (`Dalg_homog`), with rational coefficients by descent.
* **`hodge_classes_generated_by_divisors_all`**: **at every shape `τ ∉ ℝ`, every Hodge class of `Eⁿ_τ` is a rational
  combination of products of divisor classes.** CM shapes by `hodge_classes_generated_by_divisors`, the rest by
  `hodge_noncm`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeRing

attribute [-instance] Classical.decEq Classical.propDecidable

open ExteriorAlgebra
open scoped Pointwise

variable {n : ℕ}

theorem αI_cs_succ (j : ℕ) (J : Fin (j + 1) → Fin n) :
    αI (n + 1) (j + 1) (Fin.castSucc ∘ J) =
      ι ℂ (α (n + 1) (J 0).castSucc) * αI (n + 1) j (Fin.castSucc ∘ Fin.tail J) := by
  rw [ι_α_mul_αI]
  congr 1
  funext r
  refine Fin.cases ?_ (fun r => ?_) r <;> simp [Fin.tail]

theorem swap_ι (u v : M (n + 1)) (X : Λ (n + 1)) : ι ℂ u * (ι ℂ v * X) = -(ι ℂ v * (ι ℂ u * X)) := by
  rw [← mul_assoc, ← mul_assoc, ι_swap, neg_mul]

/-- **The polarization identity.** -/
theorem pol : ∀ (j : ℕ) (J : Fin j → Fin n),
    aN n * Eo (n + 1) (αI (n + 1) j (Fin.castSucc ∘ J)) - (j : ℂ) • (bN n * αI (n + 1) j (Fin.castSucc ∘ J)) ∈
      Cov (n + 1) (j - 1) := by
  intro j
  induction j with
  | zero =>
    intro J
    have h1 : αI (n + 1) 0 (Fin.castSucc ∘ J) = 1 := by simp [αI, ιMulti_apply]
    rw [h1, Eo, der_one, mul_zero, Nat.cast_zero, zero_smul, sub_zero]
    exact zero_mem _
  | succ j ih =>
    intro J
    set c := ι ℂ (α (n + 1) (J 0).castSucc) with hc
    set X := αI (n + 1) j (Fin.castSucc ∘ Fin.tail J) with hX
    have hEc : Eo (n + 1) c = ι ℂ (β (n + 1) (J 0).castSucc) := by rw [hc, Eo, der_ι, hE_α]
    have key : aN n * Eo (n + 1) (c * X) - ((j + 1 : ℕ) : ℂ) • (bN n * (c * X)) =
        Dc (n + 1) (J 0).castSucc (Fin.last n) * X - c * (aN n * Eo (n + 1) X - (j : ℂ) • (bN n * X)) := by
      rw [Eo_mul, hEc, Dc, ← aN, ← bN, hc]
      simp only [mul_add, mul_sub, sub_mul, mul_assoc, mul_smul_comm, aN, bN]
      rw [swap_ι (α (n + 1) (Fin.last n)) (β (n + 1) (J 0).castSucc),
        swap_ι (α (n + 1) (Fin.last n)) (α (n + 1) (J 0).castSucc),
        swap_ι (β (n + 1) (Fin.last n)) (α (n + 1) (J 0).castSucc)]
      push_cast
      module
    rw [αI_cs_succ, ← hc, ← hX, key, Nat.add_sub_cancel]
    refine sub_mem ?_ ?_
    · rw [← Dc_central]
      exact αI_mem_Cov j _ (Dc_mem_Dalg _ _)
    · rcases j with _ | j
      · have h1 : X = 1 := by rw [hX]; simp [αI, ιMulti_apply]
        rw [h1, Eo, der_one, mul_zero, Nat.cast_zero, zero_smul, sub_zero, mul_zero]
        exact zero_mem _
      · exact ι_α_mul_Cov _ (ih (Fin.tail J))

/-- **`αₙ E w − (k+1) βₙ w` is a highest-weight vector of weight `k`**, for `w` of weight `k + 1`. -/
theorem polCov {k : ℕ} {w : Λ n} (hw : w ∈ Cov n (k + 1)) :
    aN n * ιn n (Eo n w) - ((k : ℂ) + 1) • (bN n * ιn n w) ∈ Cov (n + 1) k := by
  refine Cov_induction (P := fun w => aN n * ιn n (Eo n w) - ((k : ℂ) + 1) • (bN n * ιn n w) ∈ Cov (n + 1) k)
    (fun x y hx hy => by
      have e : aN n * ιn n (Eo n (x + y)) - ((k : ℂ) + 1) • (bN n * ιn n (x + y)) =
          (aN n * ιn n (Eo n x) - ((k : ℂ) + 1) • (bN n * ιn n x)) +
            (aN n * ιn n (Eo n y) - ((k : ℂ) + 1) • (bN n * ιn n y)) := by
        simp only [map_add, mul_add, smul_add]; abel
      rw [e]; exact add_mem hx hy) (fun s hs Q hQ => ?_) hw
  have e : aN n * ιn n (Eo n (s * Q)) - ((k : ℂ) + 1) • (bN n * ιn n (s * Q)) =
      (aN n * Eo (n + 1) (ιn n s) - ((k : ℂ) + 1) • (bN n * ιn n s)) * ιn n Q := by
    rw [Eo_mul, Eo_Dalg hQ, mul_zero, add_zero, map_mul, map_mul, ιn_Eo]
    simp only [sub_mul, mul_assoc, smul_mul_assoc]
  rw [e]
  refine Cov_mul_Dalg ?_ (ιn_Dalg hQ)
  refine span_αI_induction (P := fun s => aN n * Eo (n + 1) (ιn n s) - ((k : ℂ) + 1) • (bN n * ιn n s) ∈ Cov (n + 1) k)
    (by simp) (fun x y hx hy => ?_) (fun c x hx => ?_) (fun J => ?_) hs
  · have e : aN n * Eo (n + 1) (ιn n (x + y)) - ((k : ℂ) + 1) • (bN n * ιn n (x + y)) =
        (aN n * Eo (n + 1) (ιn n x) - ((k : ℂ) + 1) • (bN n * ιn n x)) +
          (aN n * Eo (n + 1) (ιn n y) - ((k : ℂ) + 1) • (bN n * ιn n y)) := by
      simp only [map_add, mul_add, smul_add]; abel
    rw [e]; exact add_mem hx hy
  · have e : aN n * Eo (n + 1) (ιn n (c • x)) - ((k : ℂ) + 1) • (bN n * ιn n (c • x)) =
        c • (aN n * Eo (n + 1) (ιn n x) - ((k : ℂ) + 1) • (bN n * ιn n x)) := by
      simp only [map_smul, mul_smul_comm, smul_sub, smul_comm c]
    rw [e]; exact Submodule.smul_mem _ _ hx
  · have h := pol (k + 1) J
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    rw [ιn_αI]
    exact h

/-! ## The induction -/

theorem Λ0_algebraMap (y : Λ 0) : ∃ c : ℂ, y = algebraMap ℂ (Λ 0) c := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨r, rfl⟩
  | ι m =>
    have hm : m = 0 := funext fun i => (Nat.not_lt_zero _ i.isLt).elim
    exact ⟨0, by rw [hm, map_zero, map_zero]⟩
  | mul a b ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    exact ⟨c * d, (map_mul _ c d).symm⟩
  | add a b ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    exact ⟨c + d, (map_add _ c d).symm⟩

theorem one_mem_Cov_zero : (1 : Λ n) ∈ Cov n 0 := by
  have h : αI n 0 Fin.elim0 * 1 ∈ Cov n 0 := αI_mem_Cov 0 _ one_mem_Dalg
  simpa [αI, ιMulti_apply] using h

/-- **Highest-weight vectors are `α_I` times polynomials in the `D`s.** -/
theorem fft_cov : ∀ (n k : ℕ) (y : Λ n), Fo n y = 0 → Ho n y = (k : ℂ) • y → y ∈ Cov n k := by
  intro n
  induction n with
  | zero =>
    intro k y _ hH
    obtain ⟨c, rfl⟩ := Λ0_algebraMap y
    rw [Ho, der_algebraMap] at hH
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ one_mem_Cov_zero
    · have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      have : algebraMap ℂ (Λ 0) c = 0 := (smul_eq_zero.1 hH.symm).resolve_left hk'
      rw [this]; exact zero_mem _
  | succ n ih =>
    intro k y hF hH
    obtain ⟨y₀, y₁, y₂, y₃, rfl⟩ := dec_exists y
    rw [Fo_dec] at hF
    obtain ⟨hF0, hF1, hF2, hF3⟩ := dec_eq_zero hF
    rw [Ho_dec, smul_dec] at hH
    obtain ⟨hH0, hH1, hH2, hH3⟩ := dec_inj hH
    have hy₀ := ih k y₀ hF0 hH0
    have hy₃ := ih k y₃ hF3 hH3
    have hH2' : Ho n y₂ = ((k + 1 : ℕ) : ℂ) • y₂ := by
      rw [sub_eq_iff_eq_add] at hH2; rw [hH2]; push_cast; module
    have hy₂ := ih (k + 1) y₂ hF2 hH2'
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    set z := -((k : ℂ) + 1)⁻¹ • Eo n y₂ with hz
    have hFz : Fo n z = -y₂ := by
      rw [hz, map_smul, Cov_FE hy₂, smul_smul]
      push_cast
      rw [neg_mul, inv_mul_cancel₀ hk1, neg_one_smul]
    have hHz : Ho n z = ((k : ℂ) - 1) • z := by
      rw [hz, map_smul, HE_weight hH2', smul_comm]
      congr 1
      push_cast; ring
    have hFh : Fo n (y₁ - z) = 0 := by
      rw [map_sub, hFz, sub_neg_eq_add]; exact hF1
    have hHh : Ho n (y₁ - z) = ((k : ℂ) - 1) • (y₁ - z) := by
      rw [map_sub, hHz, smul_sub]
      congr 1
      linear_combination (norm := module) hH1
    have hah : aN n * ιn n (y₁ - z) ∈ Cov (n + 1) k := by
      rcases k with _ | k
      · have h0 : y₁ - z = 0 := neg_weight_zero (k := -1) (by norm_num) hFh (by rw [hHh]; push_cast; ring_nf)
        rw [h0, map_zero, mul_zero]; exact zero_mem _
      · have hh := ih k (y₁ - z) hFh (by rw [hHh]; push_cast; ring_nf)
        exact ι_α_mul_Cov (Fin.last n) (ιn_Cov hh)
    have hdec : dec y₀ y₁ y₂ y₃ = ιn n y₀ + aN n * ιn n (y₁ - z) +
        (-((k : ℂ) + 1)⁻¹) • (aN n * ιn n (Eo n y₂) - ((k : ℂ) + 1) • (bN n * ιn n y₂)) + ιn n y₃ * (aN n * bN n) := by
      have hc : ((k : ℂ) + 1)⁻¹ * ((k : ℂ) + 1) = 1 := inv_mul_cancel₀ hk1
      rw [Dalg_central aN_bN_mem_Dalg, mul_assoc, dec, hz]
      simp only [map_sub, map_smul, mul_sub, mul_smul_comm, smul_sub, smul_smul, neg_mul]
      rw [hc]
      module
    rw [hdec]
    refine add_mem (add_mem (add_mem (ιn_Cov hy₀) hah) (Submodule.smul_mem _ _ (polCov hy₂)))
      (Cov_mul_Dalg (ιn_Cov hy₃) aN_bN_mem_Dalg)

/-- **The first fundamental theorem for `SL₂` on `⋀(ℂ² ⊗ ℂⁿ)`: every `sl₂`-invariant is a polynomial in the `Dᵢⱼ`.** -/
theorem fft {y : Λ n} (hF : Fo n y = 0) (hH : Ho n y = 0) : y ∈ Dalg n :=
  Cov_zero_le (fft_cov n 0 y hF (by rw [hH, Nat.cast_zero, zero_smul]))

/-! ## The grading -/

theorem span_Dset_le : Submodule.span ℂ (Dset n) ≤ ⋀[ℂ]^2 (M n) := by
  rw [Submodule.span_le]
  rintro _ ⟨ij, rfl⟩
  simp only [SetLike.mem_coe, Dc]
  refine sub_mem ?_ ?_ <;> rw [ι_mul_ι_eq] <;> exact ιMulti_mem n 2 _

theorem span_Dset_pow_le (q : ℕ) : Submodule.span ℂ (Dset n) ^ q ≤ ⋀[ℂ]^(2 * q) (M n) := by
  rw [show ⋀[ℂ]^(2 * q) (M n) = (⋀[ℂ]^2 (M n)) ^ q by rw [exteriorPower, exteriorPower, pow_mul]]
  exact pow_le_pow_left' span_Dset_le q

/-- **A polynomial in the `D`s of degree `2p` is homogeneous of degree `p` in the `D`s.** -/
theorem Dalg_homog {p : ℕ} {x : Λ n} (hD : x ∈ Dalg n) (hx : x ∈ ⋀[ℂ]^(2 * p) (M n)) :
    x ∈ Submodule.span ℂ (Dset n) ^ p := by
  let 𝒜 : ℕ → Submodule ℂ (Λ n) := fun i => ⋀[ℂ]^i (M n)
  have hproj : ∀ z ∈ Dalg n, GradedRing.proj 𝒜 (2 * p) z ∈ Submodule.span ℂ (Dset n) ^ p := by
    intro z hz
    induction hz using Submodule.iSup_induction' with
    | mem q z hz =>
      have hzq : z ∈ 𝒜 (2 * q) := span_Dset_pow_le q hz
      rw [GradedRing.proj_apply]
      by_cases hq : q = p
      · subst hq
        rw [DirectSum.decompose_of_mem_same 𝒜 hzq]
        exact hz
      · rw [DirectSum.decompose_of_mem_ne 𝒜 hzq (by omega)]
        exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  have := hproj x hD
  rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hx] at this

/-! ## The Hodge classes off the corners -/

theorem Dset_pow_subset_ratH (p : ℕ) : Dset n ^ p ⊆ (RatH n (2 * p) : Set (Λ n)) := by
  induction p with
  | zero =>
    intro x hx
    rw [pow_zero, Set.mem_one] at hx
    rw [hx]; exact one_mem_ratH n
  | succ p ih =>
    intro x hx
    rw [pow_succ', Set.mem_mul] at hx
    obtain ⟨u, ⟨ij, rfl⟩, w, hw, rfl⟩ := hx
    have h := ratH_mul n 2 (2 * p) (Submodule.mul_mem_mul (Dc_mem_ratH n ij.1 ij.2) (ih hw))
    rw [show 2 * (p + 1) = 2 + 2 * p by ring]
    exact h

/-- **Off the corners every Hodge class of `Eⁿ` is a rational combination of products of the `Dᵢⱼ`.** -/
theorem hodge_noncm {τ : ℂ} (hτ : τ.im ≠ 0) (hcm : ¬ RH.CMTorus.HodgeLocus.IsCM τ) (p : ℕ) :
    Hdg n τ p ⊆ (Submodule.span ℚ (Dset n) ^ p : Submodule ℚ (Λ n)) := by
  intro x hx
  obtain ⟨hF, hH, -⟩ := sl2_kills hτ hcm hx
  have h1 : x ∈ Submodule.span ℂ (Dset n) ^ p := Dalg_homog (fft hF hH) (ratH_le_ext n (2 * p) hx.1)
  rw [Submodule.span_pow] at h1
  rw [Submodule.span_pow]
  exact descent n (2 * p) (Dset_pow_subset_ratH p) h1 hx.1

/-- **Off the corners the divisor classes of `Eⁿ` are the rational combinations of the `Dᵢⱼ`.** -/
theorem Hdg_one_noncm {τ : ℂ} (hτ : τ.im ≠ 0) (hcm : ¬ RH.CMTorus.HodgeLocus.IsCM τ) :
    Hdg n τ 1 ⊆ (Submodule.span ℚ (Dset n) : Set (Λ n)) := by
  intro x hx
  have := hodge_noncm hτ hcm 1 hx
  rwa [pow_one] at this

theorem Dset_subset_Hdg {τ : ℂ} (hτ : τ.im ≠ 0) : Dset n ⊆ Hdg n τ 1 := by
  rintro _ ⟨ij, rfl⟩
  exact D_mem_Hdg n hτ ij.1 ij.2

/-- **The Hodge classes of `Eⁿ` are generated by divisors at every shape off the real line.** -/
theorem hodge_classes_generated_by_divisors_all {τ : ℂ} (hτ : τ.im ≠ 0) (p : ℕ) :
    Hdg n τ p ⊆ (Submodule.span ℚ (Hdg n τ 1) ^ p : Submodule ℚ (Λ n)) := by
  by_cases hcm : RH.CMTorus.HodgeLocus.IsCM τ
  · exact hodge_classes_generated_by_divisors n hτ hcm p
  · intro x hx
    exact pow_le_pow_left' (Submodule.span_mono (Dset_subset_Hdg hτ)) p (hodge_noncm hτ hcm p hx)

end RH.CMTorus.HodgeRing
