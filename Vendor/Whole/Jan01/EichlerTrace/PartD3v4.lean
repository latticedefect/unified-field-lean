import Vendor.Whole.Jan01.EichlerTrace.PartD3v3

/-!
# Part D3v4: ideles of `K` and the families of local generators

Data (`Dat`): `θ ∈ O_x`, `θ² = tθ − n`, `K ∩ O_x = ℤ + ℤθ`, and the centraliser of `α₀` is that of `θ`.
* `approx`: a unit of `K_w` is `Ψ_w(κ)`, `κ ∈ K^×`, up to `x_w`-integral units;
* `glue`: a family `g` (`IsFam`) is an idele `Z ∈ Ẑ` with `Z_w = g_w` (`Rep`);
* `mk_eq_iff`: `[Z] = [Z']` in `K^× \ Ẑ / (Ẑ ∩ x Λ̂^× x⁻¹)` iff `g_w⁻¹ μ g'_w` is a unit at every `w` for one `μ ∈ K^×`;
* `exists_rep`: every class has such a representative.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3v

open RH.EichlerTrace.D4 RH.EichlerTrace.D3

variable {a b : ℚ} {t n : ℤ}

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-- The data. -/
structure Dat (t n : ℤ) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (α₀ : ℍ[ℚ, a, b]) (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (θ : ℍ[ℚ, a, b]) : Prop where
  hΛ : IsOrder Λ
  ha : a ≠ 0
  hb : b ≠ 0
  sq : θ * θ = (-(n : ℚ)) • (1 : ℍ[ℚ, a, b]) + (t : ℚ) • θ
  mem : θ ∈ Submodule.conjByFiniteIdele Λ x
  nq : ¬ ∃ q : ℚ, θ = q • (1 : ℍ[ℚ, a, b])
  hK : ∀ y ∈ Submodule.conjByFiniteIdele Λ x, (∃ u v : ℚ, y = u • (1 : ℍ[ℚ, a, b]) + v • θ) →
      ∃ u v : ℤ, y = (u : ℚ) • (1 : ℍ[ℚ, a, b]) + (v : ℚ) • θ
  cw : ∀ (w : HeightOneSpectrum (𝓞 ℚ)) (y : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ),
      y * (α₀ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) = (α₀ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * y ↔
        y * (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) = (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * y
  cg : ∀ y : ℍ[ℚ, a, b], y * α₀ = α₀ * y ↔ y * θ = θ * y

variable {Λ : Submodule ℤ ℍ[ℚ, a, b]} {α₀ : ℍ[ℚ, a, b]} {x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} {θ : ℍ[ℚ, a, b]}

/-! ## `Ψ_w : K → B_w` -/

/-- `Ψ_w(κ) = ψ(κ) ⊗ 1`. -/
noncomputable def PW (D : Dat t n Λ α₀ x θ) (w : HeightOneSpectrum (𝓞 ℚ)) :
    KQ t n →+* ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ :=
  (Algebra.TensorProduct.includeLeft : ℍ[ℚ, a, b] →ₐ[ℚ] ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ).toRingHom.comp
    (psi θ D.sq).toRingHom

theorem PW_apply (D : Dat t n Λ α₀ x θ) (w : HeightOneSpectrum (𝓞 ℚ)) (κ : KQ t n) :
    PW D w κ = psi θ D.sq κ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) := rfl

theorem PW_comm (D : Dat t n Λ α₀ x θ) (w : HeightOneSpectrum (𝓞 ℚ)) (κ : KQ t n) :
    PW D w κ * (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) = (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * PW D w κ := by
  rw [PW_apply, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, psi_comm]

theorem PW_comm_alpha (D : Dat t n Λ α₀ x θ) (w : HeightOneSpectrum (𝓞 ℚ)) (κ : KQ t n) :
    PW D w κ * (α₀ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) = (α₀ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * PW D w κ :=
  (D.cw w _).2 (PW_comm D w κ)

variable [hF : Fact (0 < 4 * n - t ^ 2)]

/-- The unit `Ψ_w(κ)`. -/
noncomputable def uPW (D : Dat t n Λ α₀ x θ) (w : HeightOneSpectrum (𝓞 ℚ)) (κ : KQ t n) (hκ : κ ≠ 0) :
    (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ where
  val := PW D w κ
  inv := PW D w κ⁻¹
  val_inv := by rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
  inv_val := by rw [← map_mul, inv_mul_cancel₀ hκ, map_one]

theorem val_inv_of (D : Dat t n Λ α₀ x θ) {w : HeightOneSpectrum (𝓞 ℚ)} (U : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ)
    {κ : KQ t n} (hκ : κ ≠ 0) (hU : (U : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = PW D w κ) :
    ((U⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = PW D w κ⁻¹ :=
  Units.inv_eq_of_mul_eq_one_right (by rw [hU, ← map_mul, mul_inv_cancel₀ hκ, map_one])

/-- **`x_w⁻¹ Ψ_w(κ) x_w ∈ Λ_w ⇔ κ ∈ ℤ_w[ω]`.** -/
theorem conj_PW_mem_iff (D : Dat t n Λ α₀ x θ) (w : HeightOneSpectrum (𝓞 ℚ)) (κ : KQ t n) :
    ((((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
        PW D w κ * (unitAt w x : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)) ∈ Submodule.localBox Λ w ↔
      IntAt w κ := by
  rw [PW_apply, psiW_eq, mem_conj_E_iff Λ D.hΛ x D.mem D.nq D.hK, algebraMap_mem_iff, algebraMap_mem_iff]
  rfl

/-- **`x_w⁻¹ Ψ_w(κ) x_w ∈ Λ_w^× ⇔ κ ∈ ℤ_w[ω]^×`.** -/
theorem conj_uPW_mem_iff (D : Dat t n Λ α₀ x θ) (w : HeightOneSpectrum (𝓞 ℚ)) (κ : KQ t n) (hκ : κ ≠ 0) :
    (unitAt w x)⁻¹ * uPW D w κ hκ * unitAt w x ∈ Submodule.localBoxUnits Λ w ↔ UnitAt w κ := by
  show _ ∧ _ ↔ _
  have e : (((unitAt w x)⁻¹ * uPW D w κ hκ * unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) =
      (unitAt w x)⁻¹ * uPW D w κ⁻¹ (inv_ne_zero hκ) * unitAt w x := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    congr 2
    exact Units.ext rfl
  rw [e]
  simp only [Units.val_mul, SetLike.mem_coe]
  rw [show ((uPW D w κ hκ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
      PW D w κ from rfl,
    show ((uPW D w κ⁻¹ (inv_ne_zero hκ) : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) :
      ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = PW D w κ⁻¹ from rfl,
    conj_PW_mem_iff, conj_PW_mem_iff]
  exact ⟨fun h => ⟨hκ, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

/-! ## Approximation -/

/-- **A unit of `K_w` is `Ψ_w(κ)` up to an `x_w`-integral unit.** -/
theorem approx (D : Dat t n Λ α₀ x θ) (w : HeightOneSpectrum (𝓞 ℚ)) (z : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ)
    (hz : (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) =
      (θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * z) :
    ∃ κ : KQ t n, κ ≠ 0 ∧
      ∃ P Q P' Q' : w.adicCompletion ℚ, P ∈ w.adicCompletionIntegers ℚ ∧ Q ∈ w.adicCompletionIntegers ℚ ∧
        P' ∈ w.adicCompletionIntegers ℚ ∧ Q' ∈ w.adicCompletionIntegers ℚ ∧
        ((z⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * PW D w κ =
          E w θ P Q ∧
        PW D w κ⁻¹ * (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = E w θ P' Q' := by
  set O := w.adicCompletionIntegers ℚ
  set L : w.adicCompletion ℚ := (ell w : w.adicCompletion ℚ)
  set θ1 := θ ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)
  have hLO : L ∈ O := natCast_mem _ _
  have hz' : ((z⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * θ1 =
      θ1 * ((z⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) := by
    set zi := ((z⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)
    set zz := (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)
    have h1 : zz * zi = 1 := Units.mul_inv z
    have h2 : zi * zz = 1 := Units.inv_mul z
    calc zi * θ1 = zi * θ1 * (zz * zi) := by rw [h1, mul_one]
      _ = zi * (zz * θ1) * zi := by rw [hz]; simp only [mul_assoc]
      _ = θ1 * zi := by rw [← mul_assoc, h2, one_mul]
  obtain ⟨s, u, hsu⟩ := cent_local D.ha D.hb D.nq (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) hz
  obtain ⟨s', u', hsu'⟩ := cent_local D.ha D.hb D.nq _ hz'
  obtain ⟨r1, hr1⟩ := exists_pow_mul_mem (w := w) s'
  obtain ⟨r2, hr2⟩ := exists_pow_mul_mem (w := w) u'
  set r := r1 + r2
  have hS : L ^ r * s' ∈ O := by
    rw [pow_add, mul_comm (L ^ r1), mul_assoc]; exact mul_mem (pow_mem hLO _) hr1
  have hU : L ^ r * u' ∈ O := by
    rw [pow_add, mul_assoc]; exact mul_mem (pow_mem hLO _) hr2
  obtain ⟨u0, c1, hc1, he1⟩ := exists_rat_approx (w := w) s (r + 1)
  obtain ⟨v0, c2, hc2, he2⟩ := exists_rat_approx (w := w) u (r + 1)
  set κ : KQ t n := ⟨u0, v0⟩
  have hn : algebraMap ℚ (w.adicCompletion ℚ) (n : ℚ) ∈ O := by rw [map_intCast]; exact intCast_mem _ _
  have ht : algebraMap ℚ (w.adicCompletion ℚ) (t : ℚ) ∈ O := by rw [map_intCast]; exact intCast_mem _ _
  set X0 := (L ^ r * s') * c1 - algebraMap ℚ _ (n : ℚ) * (L ^ r * u') * c2
  set Y0 := (L ^ r * s') * c2 + (L ^ r * u') * c1 + algebraMap ℚ _ (t : ℚ) * (L ^ r * u') * c2
  have hX0 : X0 ∈ O := sub_mem (mul_mem hS hc1) (mul_mem (mul_mem hn hU) hc2)
  have hY0 : Y0 ∈ O := add_mem (add_mem (mul_mem hS hc2) (mul_mem hU hc1)) (mul_mem (mul_mem ht hU) hc2)
  set P := 1 - L * X0
  set Q := -(L * Y0)
  have hP : P ∈ O := sub_mem (one_mem _) (mul_mem hLO hX0)
  have hQ : Q ∈ O := neg_mem (mul_mem hLO hY0)
  have hΨ : PW D w κ = E w θ s u - E w θ (L ^ (r + 1) * c1) (L ^ (r + 1) * c2) := by
    rw [PW_apply, psiW_eq, E_sub, ← he1, ← he2, sub_sub_cancel, sub_sub_cancel]
  have hA : ((z⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * PW D w κ =
      E w θ P Q := by
    rw [hΨ, mul_sub, ← hsu, Units.inv_mul, hsu', E_mul D.sq, ← E_one, E_sub]
    congr 1
    · simp only [P, X0, pow_succ]; ring
    · simp only [Q, Y0, pow_succ]; ring
  set C := 2 * X0 - L * X0 ^ 2 + algebraMap ℚ _ (t : ℚ) * Y0 - algebraMap ℚ _ (t : ℚ) * L * X0 * Y0 -
    algebraMap ℚ _ (n : ℚ) * L * Y0 ^ 2
  have hC : C ∈ O := by
    refine sub_mem (sub_mem (add_mem (sub_mem (mul_mem (natCast_mem _ 2) hX0) (mul_mem hLO (pow_mem hX0 2)))
      (mul_mem ht hY0)) (mul_mem (mul_mem (mul_mem ht hLO) hX0) hY0)) (mul_mem (mul_mem hn hLO) (pow_mem hY0 2))
  obtain ⟨hN0, hNi⟩ := one_sub_ell_mul (w := w) hC
  set N := 1 - L * C
  have hNe : P * P + algebraMap ℚ _ (t : ℚ) * P * Q + algebraMap ℚ _ (n : ℚ) * Q * Q = N := by
    simp only [N, C, P, Q]; ring
  set P' := (P + algebraMap ℚ _ (t : ℚ) * Q) * N⁻¹
  set Q' := -Q * N⁻¹
  have hEE : E w θ P Q * E w θ P' Q' = 1 := by
    rw [E_mul D.sq, ← E_one]
    congr 1
    · have : P * P' - algebraMap ℚ _ (n : ℚ) * Q * Q' = N * N⁻¹ := by rw [← hNe]; simp only [P', Q']; ring
      rw [this, mul_inv_cancel₀ hN0]
    · simp only [P', Q']; ring
  have hκ0 : κ ≠ 0 := by
    intro h0
    have : E w θ P Q = 0 := by rw [← hA, h0, map_zero, mul_zero]
    rw [this, zero_mul] at hEE
    exact zero_ne_one hEE
  refine ⟨κ, hκ0, P, Q, P', Q', hP, hQ, mul_mem (add_mem hP (mul_mem ht hQ)) hNi, mul_mem (neg_mem hQ) hNi, hA, ?_⟩
  have h1 : PW D w κ⁻¹ * (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * E w θ P Q = 1 := by
    rw [← hA, mul_assoc, Units.mul_inv_cancel_left, ← map_mul, inv_mul_cancel₀ hκ0, map_one]
  calc PW D w κ⁻¹ * (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)
      = PW D w κ⁻¹ * (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * (E w θ P Q * E w θ P' Q') := by rw [hEE, mul_one]
    _ = E w θ P' Q' := by rw [← mul_assoc, h1, one_mul]

end RH.EichlerTrace.D3v
