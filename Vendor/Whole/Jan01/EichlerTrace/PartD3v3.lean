import Vendor.Whole.Jan01.EichlerTrace.PartD3v2

/-!
# Part D3v3: `K_w = ℚ_w + ℚ_w θ` inside `B_w`, local integrality and approximation

For `θ ∈ B`, `θ² = tθ − n`, not rational:
* `comm_pure`, `cent_local`, `cent_global`: what commutes with `θ` is `s + tθ` (in `B_w`, in `B`);
* `E s t = 1 ⊗ s + θ ⊗ t`, its product (`E_mul`), its conjugate by `x_w` (`conj_E`);
* `mem_conj_E_iff`: `x_w⁻¹ E(s, t) x_w ∈ Λ_w ⇔ s, t ∈ ℤ_w` when `K ∩ O_x = ℤ + ℤθ` (the tree's `local_optimal`);
* `approx`: every unit `z` of `K_w` is `Ψ_w(κ)` up to a unit `E(P, Q)` with integral inverse `E(P', Q')`
  (`ℚ_w = ℤ[1/ℓ] + ℤ_w`, the tree's `exists_rat_sub_mem`, and `1 − ℓC ∈ ℤ_w^×`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3v

open RH.EichlerTrace.D4

/-! ## The centraliser of a pure quaternion -/

theorem comm_pure {F : Type*} [Field F] {A B : F} (hA : A ≠ 0) (hB : B ≠ 0) (h2 : (2 : F) ≠ 0)
    (y c : ℍ[F, A, B]) (hc0 : c.re = 0) (hc : c ≠ 0) (hyc : y * c = c * y) :
    ∃ x z : F, y = x • (1 : ℍ[F, A, B]) + z • c := by
  obtain ⟨y₀, y₁, y₂, y₃⟩ := y
  obtain ⟨c₀, c₁, c₂, c₃⟩ := c
  simp only at hc0
  subst hc0
  have e1 := congrArg QuaternionAlgebra.imI hyc
  have e2 := congrArg QuaternionAlgebra.imJ hyc
  have e3 := congrArg QuaternionAlgebra.imK hyc
  simp only [QuaternionAlgebra.mk_mul_mk] at e1 e2 e3
  have k1' : B * (2 * (y₃ * c₂ - y₂ * c₃)) = 0 := by linear_combination e1
  have k2' : A * (2 * (y₁ * c₃ - y₃ * c₁)) = 0 := by linear_combination e2
  have k3' : 2 * (y₁ * c₂ - y₂ * c₁) = 0 := by linear_combination e3
  have k1 : y₃ * c₂ = y₂ * c₃ := by
    have := (mul_eq_zero.1 ((mul_eq_zero.1 k1').resolve_left hB)).resolve_left h2
    linear_combination this
  have k2 : y₁ * c₃ = y₃ * c₁ := by
    have := (mul_eq_zero.1 ((mul_eq_zero.1 k2').resolve_left hA)).resolve_left h2
    linear_combination this
  have k3 : y₁ * c₂ = y₂ * c₁ := by
    have := (mul_eq_zero.1 k3').resolve_left h2
    linear_combination this
  suffices hz : ∃ z : F, y₁ = z * c₁ ∧ y₂ = z * c₂ ∧ y₃ = z * c₃ by
    obtain ⟨z, hz1, hz2, hz3⟩ := hz
    refine ⟨y₀, z, ?_⟩
    ext <;> simp [hz1, hz2, hz3]
  by_cases h1 : c₁ = 0
  · by_cases h2' : c₂ = 0
    · have h3 : c₃ ≠ 0 := by
        intro h3
        apply hc
        rw [h1, h2', h3]
        rfl
      refine ⟨y₃ / c₃, ?_, ?_, by field_simp⟩
      · have : y₁ * c₃ = 0 := by rw [k2, h1, mul_zero]
        rw [h1, mul_zero]
        exact (mul_eq_zero.1 this).resolve_right h3
      · have : y₂ * c₃ = 0 := by rw [← k1, h2', mul_zero]
        rw [h2', mul_zero]
        exact (mul_eq_zero.1 this).resolve_right h3
    · refine ⟨y₂ / c₂, ?_, by field_simp, ?_⟩
      · have : y₁ * c₂ = 0 := by rw [k3, h1, mul_zero]
        rw [h1, mul_zero]
        exact (mul_eq_zero.1 this).resolve_right h2'
      · field_simp
        linear_combination k1
  · refine ⟨y₁ / c₁, by field_simp, ?_, ?_⟩
    · field_simp
      linear_combination -k3
    · field_simp
      linear_combination -k2

variable {a b : ℚ} {t n : ℤ}

/-! ## `θ` and `ψ : K → B` -/

section Theta

variable (θ : ℍ[ℚ, a, b])

/-- The pure part of `θ`. -/
def pureOf : ℍ[ℚ, a, b] := θ - θ.re • (1 : ℍ[ℚ, a, b])

theorem pureOf_re : (pureOf θ).re = 0 := by simp [pureOf]

theorem pureOf_ne_zero (hθQ : ¬ ∃ q : ℚ, θ = q • (1 : ℍ[ℚ, a, b])) : pureOf θ ≠ 0 := fun h =>
  hθQ ⟨θ.re, sub_eq_zero.1 h⟩

/-- `ψ : K → B`, `ω ↦ θ`. -/
noncomputable def psi (hθ : θ * θ = (-(n : ℚ)) • (1 : ℍ[ℚ, a, b]) + (t : ℚ) • θ) : KQ t n →ₐ[ℚ] ℍ[ℚ, a, b] :=
  QuadraticAlgebra.lift ⟨θ, hθ⟩

variable {θ}

theorem psi_apply (hθ : θ * θ = (-(n : ℚ)) • (1 : ℍ[ℚ, a, b]) + (t : ℚ) • θ) (κ : KQ t n) :
    psi θ hθ κ = κ.re • (1 : ℍ[ℚ, a, b]) + κ.im • θ := rfl

theorem psi_comm (hθ : θ * θ = (-(n : ℚ)) • (1 : ℍ[ℚ, a, b]) + (t : ℚ) • θ) (κ : KQ t n) :
    psi θ hθ κ * θ = θ * psi θ hθ κ := by
  rw [psi_apply]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- **What commutes with `θ` in `B` is `ψ(K)`.** -/
theorem cent_global (ha : a ≠ 0) (hb : b ≠ 0) (hθ : θ * θ = (-(n : ℚ)) • (1 : ℍ[ℚ, a, b]) + (t : ℚ) • θ)
    (hθQ : ¬ ∃ q : ℚ, θ = q • (1 : ℍ[ℚ, a, b])) (y : ℍ[ℚ, a, b]) (hy : y * θ = θ * y) :
    ∃ κ : KQ t n, psi θ hθ κ = y := by
  have hy' : y * pureOf θ = pureOf θ * y := by
    simp only [pureOf, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hy]
  obtain ⟨x, z, hxz⟩ := comm_pure ha hb two_ne_zero y (pureOf θ) (pureOf_re θ) (pureOf_ne_zero θ hθQ) hy'
  refine ⟨⟨x - z * θ.re, z⟩, ?_⟩
  rw [psi_apply, hxz, pureOf]
  simp only
  rw [smul_sub, smul_smul, sub_smul]
  abel

end Theta

/-! ## `K_w` inside `B_w` -/

section Local

variable (w : HeightOneSpectrum (𝓞 ℚ)) (θ : ℍ[ℚ, a, b])

/-- `E(s, t) = s + tθ` in `B_w`. -/
noncomputable def E (s u : w.adicCompletion ℚ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ :=
  (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] s + θ ⊗ₜ[ℚ] u

variable {w θ}

theorem E_sub (s u s' u' : w.adicCompletion ℚ) : E w θ s u - E w θ s' u' = E w θ (s - s') (u - u') := by
  simp only [E, TensorProduct.tmul_sub]; abel

theorem E_one : E w θ 1 0 = 1 := by
  simp [E, Algebra.TensorProduct.one_def]

theorem theta_tmul (u : w.adicCompletion ℚ) :
    θ ⊗ₜ[ℚ] u = ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] u) * (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem E_mul (hθ : θ * θ = (-(n : ℚ)) • (1 : ℍ[ℚ, a, b]) + (t : ℚ) • θ) (s u s' u' : w.adicCompletion ℚ) :
    E w θ s u * E w θ s' u' = E w θ (s * s' - algebraMap ℚ _ (n : ℚ) * u * u')
      (s * u' + u * s' + algebraMap ℚ _ (t : ℚ) * u * u') := by
  have h1 : ((-(n : ℚ)) • (u * u') : w.adicCompletion ℚ) = -(algebraMap ℚ _ (n : ℚ) * u * u') := by
    rw [Algebra.smul_def, map_neg]; ring
  have h2 : ((t : ℚ) • (u * u') : w.adicCompletion ℚ) = algebraMap ℚ _ (t : ℚ) * u * u' := by
    rw [Algebra.smul_def]; ring
  simp only [E, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hθ,
    TensorProduct.add_tmul, TensorProduct.smul_tmul, h1, h2]
  rw [TensorProduct.tmul_neg, TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.tmul_add,
    mul_comm u s']
  abel

theorem psiW_eq (hθ : θ * θ = (-(n : ℚ)) • (1 : ℍ[ℚ, a, b]) + (t : ℚ) • θ) (κ : KQ t n) :
    psi θ hθ κ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) = E w θ (algebraMap ℚ _ κ.re) (algebraMap ℚ _ κ.im) := by
  rw [psi_apply, TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul, E,
    Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]

/-- The conjugate of `E(s, u)`. -/
theorem conj_E (x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) (s u : w.adicCompletion ℚ) :
    ((x⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * E w θ s u *
        (x : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
      (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] s + ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] u) *
        (((x⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
          (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (x : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)) := by
  have hc : ∀ c : w.adicCompletion ℚ, ∀ y : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ,
      y * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) = ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) * y :=
    fun c y => RH.OggTheorem.one_tmul_comm w c y
  have h1 : ((x⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] s) * (x : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] s := by
    rw [hc s, mul_assoc, Units.inv_mul, mul_one]
  have h2 : ((x⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      (((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] u) * (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ))) *
        (x : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
      ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] u) *
        (((x⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
          (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (x : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)) := by
    rw [← mul_assoc, hc u]; simp only [mul_assoc]
  rw [E, theta_tmul (θ := θ) u, mul_add, add_mul, h1, h2]

/-- **`x_w⁻¹ E(s, u) x_w ∈ Λ_w ⇔ s, u ∈ ℤ_w`** when `K ∩ O_x = ℤ + ℤθ`. -/
theorem mem_conj_E_iff (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hθx : θ ∈ Submodule.conjByFiniteIdele Λ x) (hθQ : ¬ ∃ q : ℚ, θ = q • (1 : ℍ[ℚ, a, b]))
    (hK : ∀ y ∈ Submodule.conjByFiniteIdele Λ x, (∃ u v : ℚ, y = u • (1 : ℍ[ℚ, a, b]) + v • θ) →
      ∃ u v : ℤ, y = (u : ℚ) • (1 : ℍ[ℚ, a, b]) + (v : ℚ) • θ) (s u : w.adicCompletion ℚ) :
    ((((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
        E w θ s u * (unitAt w x : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)) ∈ Submodule.localBox Λ w ↔
      s ∈ w.adicCompletionIntegers ℚ ∧ u ∈ w.adicCompletionIntegers ℚ := by
  rw [conj_E]
  constructor
  · exact RH.EichlerTrace.D3.local_optimal Λ hΛ x θ hθx hθQ hK w s u
  · rintro ⟨hs, hu⟩
    exact add_mem (tmul_mem_localBox Λ w hΛ.one_mem hs)
      (one_tmul_mul_mem_localBox Λ w (RH.EichlerTrace.D3.conj_mem_localBox x hθx w) hu)

theorem mem_E_of_mem (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (hθ : θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) ∈ Submodule.localBox Λ w) {s u : w.adicCompletion ℚ}
    (hs : s ∈ w.adicCompletionIntegers ℚ) (hu : u ∈ w.adicCompletionIntegers ℚ) :
    E w θ s u ∈ Submodule.localBox Λ w := by
  rw [E, theta_tmul (θ := θ) u]
  exact add_mem (tmul_mem_localBox Λ w hΛ.one_mem hs) (one_tmul_mul_mem_localBox Λ w hθ hu)

theorem algebraMap_mem_iff (q : ℚ) :
    algebraMap ℚ (w.adicCompletion ℚ) q ∈ w.adicCompletionIntegers ℚ ↔ w.valuation ℚ q ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, valued_algebraMap]

/-! ## The centraliser in `B_w` -/

/-- **What commutes with `θ` in `B_w` is `E(ℚ_w, ℚ_w)`.** -/
theorem cent_local (ha : a ≠ 0) (hb : b ≠ 0) (hθQ : ¬ ∃ q : ℚ, θ = q • (1 : ℍ[ℚ, a, b]))
    (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)
    (hz : z * (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) = (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * z) :
    ∃ s u : w.adicCompletion ℚ, z = E w θ s u := by
  set F := w.adicCompletion ℚ
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  obtain ⟨φ, hφ1, hφ⟩ := QuaternionAlgebra.exists_ringEquiv_tensorProduct_forall_one_tmul_of_algEquiv
    (R := ℚ) (S := F) (c₁ := a) (c₂ := (0 : ℚ)) (c₃ := b)
    (d₁ := algebraMap ℚ F a) (d₂ := (0 : F)) (d₃ := algebraMap ℚ F b) rfl (map_zero _) rfl
    (AlgEquiv.refl : ℍ[F, algebraMap ℚ F a, algebraMap ℚ F b] ≃ₐ[F] ℍ[F, algebraMap ℚ F a, algebraMap ℚ F b])
  set c : ℍ[F, algebraMap ℚ F a, algebraMap ℚ F b] :=
    ⟨algebraMap ℚ F θ.re, algebraMap ℚ F θ.imI, algebraMap ℚ F θ.imJ, algebraMap ℚ F θ.imK⟩ with hc
  have hφθ : ∀ r : F, φ (θ ⊗ₜ[ℚ] r) = r • c := fun r => by rw [hφ]; rfl
  set c0 : ℍ[F, algebraMap ℚ F a, algebraMap ℚ F b] := c - (algebraMap ℚ F θ.re) • 1 with hc0
  have hc0re : c0.re = 0 := by simp [hc0, hc]
  have hc0ne : c0 ≠ 0 := by
    intro h0
    apply hθQ
    refine ⟨θ.re, ?_⟩
    have h1 := congrArg QuaternionAlgebra.imI h0
    have h2 := congrArg QuaternionAlgebra.imJ h0
    have h3 := congrArg QuaternionAlgebra.imK h0
    simp [hc0, hc] at h1 h2 h3
    ext <;> simp [h1, h2, h3]
  have hzc : φ z * c = c * φ z := by
    have := congrArg φ hz
    rw [map_mul, map_mul, hφθ, one_smul] at this
    exact this
  have hzc0 : φ z * c0 = c0 * φ z := by
    simp only [hc0, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hzc]
  obtain ⟨x, y, hxy⟩ := comm_pure (by simpa using ha) (by simpa using hb) two_ne_zero (φ z) c0 hc0re hc0ne hzc0
  refine ⟨x - y * algebraMap ℚ F θ.re, y, φ.injective ?_⟩
  rw [hxy, E, map_add, hφ1, hφθ, hc0, smul_sub, smul_smul, sub_smul]
  abel

/-! ## `p`-adic approximation -/

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

theorem ell_eq : (ell w : ℕ) = (Rat.HeightOneSpectrum.primesEquiv w : ℕ) := rfl

theorem ell_ne_zero' : (ell w : w.adicCompletion ℚ) ≠ 0 := by
  have : CharZero (w.adicCompletion ℚ) := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  exact_mod_cast (ell_prime w).ne_zero

/-- `ℓ^r s ∈ ℤ_w` for some `r`. -/
theorem exists_pow_mul_mem (s : w.adicCompletion ℚ) :
    ∃ r : ℕ, (ell w : w.adicCompletion ℚ) ^ r * s ∈ w.adicCompletionIntegers ℚ := by
  set ℓ : ℕ := (Rat.HeightOneSpectrum.primesEquiv w : ℕ) with hℓ
  have hℓp : ℓ.Prime := (Rat.HeightOneSpectrum.primesEquiv w).2
  haveI : Fact (ell w).Prime := ⟨ell_prime w⟩
  set e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv w s
  have h1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓp.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖e‖ h1
  refine ⟨k, ?_⟩
  rw [RH.OggTheorem.mem_adicCompletionIntegers_iff_norm, map_mul, map_pow, map_natCast]
  rw [norm_mul, norm_pow]
  have : ‖((ell w : ℕ) : ℚ_[Rat.HeightOneSpectrum.primesEquiv w])‖ = (ℓ : ℝ)⁻¹ := Padic.norm_p
  rw [this]
  have hpos : (0 : ℝ) < (ℓ : ℝ) ^ k := by positivity
  rw [inv_pow, inv_mul_le_iff₀ hpos, mul_one]
  exact hk.le

/-- `s = u + ℓ^r c` with `u ∈ ℚ`, `c ∈ ℤ_w`. -/
theorem exists_rat_approx (s : w.adicCompletion ℚ) (r : ℕ) :
    ∃ u : ℚ, ∃ c ∈ w.adicCompletionIntegers ℚ, s - algebraMap ℚ _ u = (ell w : w.adicCompletion ℚ) ^ r * c := by
  have hℓ := pow_ne_zero r (ell_ne_zero' (w := w))
  obtain ⟨q, -, hq⟩ := RH.EichlerTrace.D3.exists_rat_sub_mem w (s / (ell w : w.adicCompletion ℚ) ^ r)
  refine ⟨q * (ell w : ℚ) ^ r, _, hq, ?_⟩
  rw [map_mul, map_pow, map_natCast]
  field_simp

/-- `1 − ℓC` is a unit of `ℤ_w`. -/
theorem one_sub_ell_mul {C : w.adicCompletion ℚ} (hC : C ∈ w.adicCompletionIntegers ℚ) :
    1 - (ell w : w.adicCompletion ℚ) * C ≠ 0 ∧
      (1 - (ell w : w.adicCompletion ℚ) * C)⁻¹ ∈ w.adicCompletionIntegers ℚ := by
  set O := w.adicCompletionIntegers ℚ
  have hℓ : O.valuation ((ell w : ℕ) : w.adicCompletion ℚ) < 1 := by
    have := (RH.OggTheorem.valuation_intCast_lt_one_iff w (ell w : ℤ)).2 dvd_rfl
    simpa using this
  have hC' := (O.valuation_le_one_iff C).2 hC
  have hlt : O.valuation ((ell w : w.adicCompletion ℚ) * C) < 1 := by
    rw [map_mul]
    calc O.valuation (ell w : w.adicCompletion ℚ) * O.valuation C ≤ O.valuation (ell w : w.adicCompletion ℚ) * 1 :=
          mul_le_mul' le_rfl hC'
      _ < 1 := by rw [mul_one]; exact hℓ
  have h1 := Valuation.map_one_sub_of_lt _ hlt
  obtain ⟨h0, -, hi⟩ := (RH.OggTheorem.valuation_eq_one_iff_mem_inv_mem O _).1 h1
  exact ⟨h0, hi⟩

end Local

end RH.EichlerTrace.D3v
