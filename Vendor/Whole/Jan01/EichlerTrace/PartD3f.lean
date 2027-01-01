import Vendor.Whole.Jan01.EichlerTrace.PartD3d

/-!
# Part D3f: the local–global step, reduced to three statements

`K^× \ X_f / Λ̂^×` fibres over the local factor at `p`, `T = ℚ_p(α₀)^× \ B_p^× / Λ_p^×`, by `τ(x) = [x_p]`; over each
`t ∈ T` with a base point `x_t ∈ X_f`, `τ(x_t) = t`, the fibre is `K^× \ Ẑ / (Ẑ ∩ x_t Λ̂^× x_t⁻¹)`, `Ẑ` the centraliser
of `α₀` in `B̂^×` (`= (K ⊗ 𝔸_f)^×`), by `z ↦ [z x_t]`. So (`embQuot_equiv_of`)

  `K^× \ X_f / Λ̂^× ≃ Σ_t K^× \ Ẑ / Ŝ_t^× ≃ Pic(O_e) × T`.

Proved here: the fibration and its bookkeeping (`tau`, `tau_diag_mul_mul`, `tau_mul_left`, `mul_mem_condSet`,
`embQuot_equiv_of`). Proved elsewhere and used here:
* `exists_mem_condSet_tau` (**existence**): every `t ∈ T` is `τ(x)` for some `x ∈ X_f` (a global embedding, D0, made
  optimal place by place: at `ℓ ≠ p` by the regular representation of `O_e ⊗ ℤ_ℓ` on itself, at `p` any `x_p`);
* `exists_eq_mul_mul_of_tau_eq` (**transitivity**): `x, y ∈ X_f`, `τ x = τ y` ⟹ `y ∈ Ẑ x Λ̂^×` (at `ℓ ≠ p` Part D1 with
  `RH.OggTheorem.exists_eq_smul_add_smul_mul_mul` after FLT's splitting `B_ℓ ≅ M₂(ℚ_ℓ)`, `Λ_ℓ ≅ M₂(ℤ_ℓ)`);
* `picQuot_equiv` (**the idelic Picard group**): `K^× \ Ẑ / (Ẑ ∩ x Λ̂^× x⁻¹) ≃ Pic(O_e)` for `x ∈ X_f`.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-! ## Centralisers and local units as subgroups -/

/-- The units commuting with `c`. -/
def cUnits {R : Type*} [Ring R] (c : R) : Subgroup Rˣ where
  carrier := {x | (x : R) * c = c * x}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at *
    calc ((x⁻¹ : Rˣ) : R) * c = ((x⁻¹ : Rˣ) : R) * (c * x) * ((x⁻¹ : Rˣ) : R) := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = ((x⁻¹ : Rˣ) : R) * (x * c) * ((x⁻¹ : Rˣ) : R) := by rw [hx]
      _ = c * ((x⁻¹ : Rˣ) : R) := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem mem_cUnits {R : Type*} [Ring R] {c : R} {x : Rˣ} : x ∈ cUnits c ↔ (x : R) * c = c * x := Iff.rfl

/-- `Ẑ`: the centraliser of `α₀` in `B̂^×`. -/
noncomputable abbrev Zc (α₀ : ℍ[ℚ, a, b]) : Subgroup (𝔸H)ˣ := cUnits (α₀ ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ))

/-- `ℚ_p(α₀)^×` in `B_v^×`. -/
noncomputable abbrev Hv (α₀ : ℍ[ℚ, a, b]) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ :=
  cUnits (α₀ ⊗ₜ[ℚ] (1 : v.adicCompletion ℚ))

/-- `Λ_v^×` as a subgroup. -/
noncomputable def Kv (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ)ˣ where
  carrier := Submodule.localBoxUnits Λ v
  one_mem' := by
    refine ⟨?_, ?_⟩ <;>
    · simp only [inv_one, Units.val_one, Algebra.TensorProduct.one_def]
      exact tmul_one_mem_localBox Λ v hΛ.one_mem
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]
      exact RH.FLTLaws.localBox_mul_mem (fun _ h _ h' => hΛ.mul_mem h h') hx hy
    · rw [mul_inv_rev, Units.val_mul]
      exact RH.FLTLaws.localBox_mul_mem (fun _ h _ h' => hΛ.mul_mem h h') hy' hx'
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨hx', by rw [inv_inv]; exact hx⟩

theorem Kdiag_le_Zc (α₀ : ℍ[ℚ, a, b]) : Kdiag α₀ ≤ Zc α₀ := by
  rintro _ ⟨κ, hκ, rfl⟩
  rw [mem_cUnits, Submodule.val_finiteIdeleDiagonal_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, hκ]

/-! ## The `p`-type -/

/-- **`τ(x) = [x_p] ∈ ℚ_p(α₀)^× \ B_p^× / Λ_p^×`.** -/
noncomputable def tau (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) (α₀ : ℍ[ℚ, a, b])
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : (𝔸H)ˣ) : localFactor Λ α₀ v :=
  DoubleCoset.mk (Hv α₀ v) (Kv Λ hΛ v) (unitAt v x)

section Tau

variable (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) (α₀ : ℍ[ℚ, a, b]) (v : HeightOneSpectrum (𝓞 ℚ))

theorem unitAt_mem_Hv {z : (𝔸H)ˣ} (hz : z ∈ Zc α₀) : unitAt v z ∈ Hv α₀ v := by
  rw [mem_cUnits] at hz ⊢
  have := congrArg (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v) hz
  rw [map_mul, map_mul, finiteAdeleEvalAt_tmul_one] at this
  rw [coe_unitAt]
  exact this

theorem unitAt_mem_Kv {u : (𝔸H)ˣ} (hu : u ∈ Submodule.finiteIdeleStabilizer Λ) : unitAt v u ∈ Kv Λ hΛ v :=
  (QuaternionAlgebra.IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits Λ hΛ u).1
    hu v

theorem tau_mul_left {z : (𝔸H)ˣ} (hz : z ∈ Zc α₀) (x : (𝔸H)ˣ) : tau Λ hΛ α₀ v (z * x) = tau Λ hΛ α₀ v x := by
  unfold tau
  rw [unitAt_mul]
  exact ((DoubleCoset.eq _ _ _ _).2 ⟨_, unitAt_mem_Hv α₀ v hz, 1, one_mem _, by rw [mul_one]⟩).symm

theorem tau_mul_right {u : (𝔸H)ˣ} (hu : u ∈ Submodule.finiteIdeleStabilizer Λ) (x : (𝔸H)ˣ) :
    tau Λ hΛ α₀ v (x * u) = tau Λ hΛ α₀ v x := by
  unfold tau
  rw [unitAt_mul]
  exact ((DoubleCoset.eq _ _ _ _).2 ⟨1, one_mem _, _, unitAt_mem_Kv Λ hΛ v hu, by rw [one_mul]⟩).symm

end Tau

/-! ## `Ẑ` preserves `X_f` -/

theorem tmul_one_comm_of_mem_span {z : (𝔸H)ˣ} {α₀ : ℍ[ℚ, a, b]} (hz : z ∈ Zc α₀) (c e : ℚ) :
    (z : 𝔸H) * ((c • (1 : ℍ[ℚ, a, b]) + e • α₀) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) =
      ((c • (1 : ℍ[ℚ, a, b]) + e • α₀) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) * z := by
  rw [mem_cUnits] at hz
  rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hz]

/-- `K ∩ O_{zx} = K ∩ O_x` for `z ∈ Ẑ`. -/
theorem mem_conj_Zc_mul_iff (Λ : Submodule ℤ ℍ[ℚ, a, b]) {α₀ : ℍ[ℚ, a, b]} {z : (𝔸H)ˣ} (hz : z ∈ Zc α₀)
    (x : (𝔸H)ˣ) (c e : ℚ) :
    c • (1 : ℍ[ℚ, a, b]) + e • α₀ ∈ Submodule.conjByFiniteIdele Λ (z * x) ↔
      c • (1 : ℍ[ℚ, a, b]) + e • α₀ ∈ Submodule.conjByFiniteIdele Λ x := by
  rw [PartA.mem_conj_iff, PartA.mem_conj_iff]
  have : (((z * x)⁻¹ : (𝔸H)ˣ) : 𝔸H) * ((c • (1 : ℍ[ℚ, a, b]) + e • α₀) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) *
      ((z * x : (𝔸H)ˣ) : 𝔸H) = ((x⁻¹ : (𝔸H)ˣ) : 𝔸H) *
        ((c • (1 : ℍ[ℚ, a, b]) + e • α₀) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) * (x : 𝔸H) := by
    have hY : (((z⁻¹ : (𝔸H)ˣ) : 𝔸H)) * ((c • (1 : ℍ[ℚ, a, b]) + e • α₀) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) *
        (z : 𝔸H) = ((c • (1 : ℍ[ℚ, a, b]) + e • α₀) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) := by
      rw [mul_assoc, ← tmul_one_comm_of_mem_span hz, ← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    conv_rhs => rw [← hY]
    simp only [mul_assoc]
  rw [this]

/-- `Ẑ X_f = X_f`. -/
theorem mul_mem_condSet (Λ : Submodule ℤ ℍ[ℚ, a, b]) {α₀ : ℍ[ℚ, a, b]} {f : ℕ} {z : (𝔸H)ˣ} (hz : z ∈ Zc α₀)
    {x : (𝔸H)ˣ} (hx : x ∈ condSet Λ α₀ f) : z * x ∈ condSet Λ α₀ f := by
  have key : ∀ y : ℍ[ℚ, a, b], (∃ c e : ℚ, y = c • (1 : ℍ[ℚ, a, b]) + e • α₀) →
      (y ∈ Submodule.conjByFiniteIdele Λ (z * x) ↔ y ∈ Submodule.conjByFiniteIdele Λ x) := by
    rintro y ⟨c, e, rfl⟩
    exact mem_conj_Zc_mul_iff Λ hz x c e
  have hα : α₀ ∈ Submodule.conjByFiniteIdele Λ (z * x) :=
    (key α₀ ⟨0, 1, by simp⟩).2 hx.1
  refine ⟨hα, ?_⟩
  have hc : ∀ g : ℕ, CondAt (Submodule.conjByFiniteIdele Λ (z * x)) α₀ g ↔
      CondAt (Submodule.conjByFiniteIdele Λ x) α₀ g := by
    intro g
    constructor
    · intro h y hy hyK
      exact h y ((key y hyK).2 hy) hyK
    · intro h y hy hyK
      exact h y ((key y hyK).1 hy) hyK
  have hx2 := hx.2
  rw [hasEmbeddingConductor_iff] at hx2 ⊢
  simp only [hc]
  exact hx2

/-! ## The three statements -/

/-- `Ẑ ∩ x Λ̂^× x⁻¹`, inside `Ẑ`. -/
noncomputable def stabZ (Λ : Submodule ℤ ℍ[ℚ, a, b]) (α₀ : ℍ[ℚ, a, b]) (x : (𝔸H)ˣ) : Subgroup ↥(Zc α₀) :=
  ((Submodule.finiteIdeleStabilizer Λ).map (MulAut.conj x).toMonoidHom).subgroupOf (Zc α₀)

/-- **`K^× \ Ẑ / (Ẑ ∩ x Λ̂^× x⁻¹)`**, the idelic Picard group of `K ∩ O_x`. -/
def picQuot (Λ : Submodule ℤ ℍ[ℚ, a, b]) (α₀ : ℍ[ℚ, a, b]) (x : (𝔸H)ˣ) : Type :=
  DoubleCoset.Quotient (((Kdiag α₀).subgroupOf (Zc α₀) : Subgroup ↥(Zc α₀)) : Set ↥(Zc α₀))
    ((stabZ Λ α₀ x : Subgroup ↥(Zc α₀)) : Set ↥(Zc α₀))


/-! ## The fibration -/

section Fibration

variable (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) (α₀ : ℍ[ℚ, a, b]) (v : HeightOneSpectrum (𝓞 ℚ)) (f : ℕ)

theorem fibreMap_wd (xt : localFactor Λ α₀ v → (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (t : localFactor Λ α₀ v) (z z' : ↥(Zc α₀))
    (h : (DoubleCoset.setoid (((Kdiag α₀).subgroupOf (Zc α₀) : Subgroup ↥(Zc α₀)) : Set ↥(Zc α₀))
      ((stabZ Λ α₀ (xt t) : Subgroup ↥(Zc α₀)) : Set ↥(Zc α₀))) z z') :
    DoubleCoset.mk (Kdiag α₀) (Submodule.finiteIdeleStabilizer Λ) ((z : (𝔸H)ˣ) * xt t) =
      DoubleCoset.mk (Kdiag α₀) (Submodule.finiteIdeleStabilizer Λ) ((z' : (𝔸H)ˣ) * xt t) := by
  obtain ⟨k, hk, s, hs, hz'⟩ := DoubleCoset.rel_iff.1 h
  have hk' := (Subgroup.mem_subgroupOf).1 hk
  have hs' := (Subgroup.mem_subgroupOf).1 hs
  obtain ⟨u, hu, hus⟩ := Subgroup.mem_map.1 hs'
  refine (DoubleCoset.eq _ _ _ _).2 ⟨k, hk', u, hu, ?_⟩
  rw [hz']
  simp only [Subgroup.coe_mul]
  rw [← hus]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

/-- `(t, [z]) ↦ [z x_t]`. -/
noncomputable def fibreMap (xt : localFactor Λ α₀ v → (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hX : ∀ t, xt t ∈ condSet Λ α₀ f) : (Σ t : localFactor Λ α₀ v, picQuot Λ α₀ (xt t)) → embQuot Λ α₀ f :=
  fun tc => Quotient.lift (s := DoubleCoset.setoid _ _)
    (fun z : ↥(Zc α₀) => (⟨DoubleCoset.mk (Kdiag α₀) (Submodule.finiteIdeleStabilizer Λ) ((z : (𝔸H)ˣ) * xt tc.1),
      _, mul_mem_condSet Λ z.2 (hX tc.1), rfl⟩ : embQuot Λ α₀ f))
    (fun z z' h => Subtype.ext (fibreMap_wd Λ α₀ v xt tc.1 z z' h)) tc.2

theorem fibreMap_injective (xt : localFactor Λ α₀ v → (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hX : ∀ t, xt t ∈ condSet Λ α₀ f) (hXt : ∀ t, tau Λ hΛ α₀ v (xt t) = t)
    (tc tc' : Σ t : localFactor Λ α₀ v, picQuot Λ α₀ (xt t))
    (h : fibreMap Λ α₀ v f xt hX tc = fibreMap Λ α₀ v f xt hX tc') : tc = tc' := by
  obtain ⟨t, c⟩ := tc
  obtain ⟨t', c'⟩ := tc'
  induction c using Quotient.inductionOn with
  | h z =>
  induction c' using Quotient.inductionOn with
  | h z' =>
  have h' := congrArg Subtype.val h
  simp only [fibreMap] at h'
  change DoubleCoset.mk _ _ _ = DoubleCoset.mk _ _ _ at h'
  obtain ⟨k, hk, u, hu, hkk⟩ := (DoubleCoset.eq _ _ _ _).1 h'
  -- the types agree
  have htt : t = t' := by
    have e1 := congrArg (tau Λ hΛ α₀ v) hkk
    rw [tau_mul_right Λ hΛ α₀ v hu, tau_mul_left Λ hΛ α₀ v (Kdiag_le_Zc α₀ hk),
      tau_mul_left Λ hΛ α₀ v z.2, tau_mul_left Λ hΛ α₀ v z'.2, hXt, hXt] at e1
    exact e1.symm
  subst htt
  congr 1
  apply Quotient.sound
  -- `z' = k z s` with `s = x_t u x_t⁻¹`
  have hsZ : xt t * u * (xt t)⁻¹ ∈ Zc α₀ := by
    have : xt t * u * (xt t)⁻¹ = (z : (𝔸H)ˣ)⁻¹ * k⁻¹ * z' := by
      calc xt t * u * (xt t)⁻¹ = (z : (𝔸H)ˣ)⁻¹ * k⁻¹ * (k * (z * xt t) * u) * (xt t)⁻¹ := by group
        _ = _ := by rw [← hkk]; group
    rw [this]
    exact mul_mem (mul_mem (inv_mem z.2) (inv_mem (Kdiag_le_Zc α₀ hk))) z'.2
  refine DoubleCoset.rel_iff.2 ⟨⟨k, Kdiag_le_Zc α₀ hk⟩, (Subgroup.mem_subgroupOf).2 hk, ⟨_, hsZ⟩,
    (Subgroup.mem_subgroupOf).2 (Subgroup.mem_map.2 ⟨u, hu, rfl⟩), ?_⟩
  apply Subtype.ext
  simp only [Subgroup.coe_mul]
  calc (z' : (𝔸H)ˣ) = k * (z * xt t) * u * (xt t)⁻¹ := by rw [← hkk]; group
    _ = _ := by group

theorem fibreMap_surjective (xt : localFactor Λ α₀ v → (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hX : ∀ t, xt t ∈ condSet Λ α₀ f) (hXt : ∀ t, tau Λ hΛ α₀ v (xt t) = t)
    (htrans : ∀ x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, x ∈ condSet Λ α₀ f → y ∈ condSet Λ α₀ f →
      tau Λ hΛ α₀ v x = tau Λ hΛ α₀ v y → ∃ z ∈ Zc α₀, ∃ u ∈ Submodule.finiteIdeleStabilizer Λ, y = z * x * u) :
    Function.Surjective (fibreMap Λ α₀ v f xt hX) := by
  rintro ⟨q, y, hy, rfl⟩
  obtain ⟨z, hz, u, hu, hyz⟩ := htrans (xt (tau Λ hΛ α₀ v y)) y (hX _) hy (hXt _)
  refine ⟨⟨tau Λ hΛ α₀ v y, DoubleCoset.mk _ _ ⟨z, hz⟩⟩, ?_⟩
  apply Subtype.ext
  show DoubleCoset.mk (Kdiag α₀) (Submodule.finiteIdeleStabilizer Λ) (z * xt (tau Λ hΛ α₀ v y)) =
    DoubleCoset.mk (Kdiag α₀) (Submodule.finiteIdeleStabilizer Λ) y
  conv_rhs => rw [hyz]
  exact (DoubleCoset.eq _ _ _ _).2 ⟨1, one_mem _, u, hu, by rw [one_mul]⟩

end Fibration

end RH.EichlerTrace.D3
