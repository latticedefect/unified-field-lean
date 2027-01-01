import Vendor.Whole.Jan01.EichlerTrace.PartA
import Vendor.Whole.Jan01.EichlerTrace.PartFa
import Vendor.Whole.Jan01.EichlerTrace.PartFb
import Vendor.Dec12.HeckeCosets
import Vendor.Whole.Dec30.BrandtCommute.Solution
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerAdic
import Vendor.FLT.Theorems.Thm_Submodule_mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits
import Vendor.FLT.Theorems.Thm_Submodule_exists_units_finiteAdeleEvalAt_eq

/-!
# Part F, adelic: the prime Hecke set read at the place over `ℓ`

At the place `v` over `ℓ`, in a frame `φ : B_v ≃ M₂(ℚ_ℓ)` with `Λ_v = M₂(ℤ_ℓ)` (FLT's `exists_standard_frame`):

* `unif_at`: `ℤ_ℓ ⊆ ℚ_ℓ` with `L = ℓ` is a uniformiser datum (`RH.OggTheorem.div_mem_of_valuation_lt_one`,
  `exists_int_valuation_sub_lt_one`: the maximal ideal is `ℓ ℤ_ℓ`, the residue field `𝔽_ℓ`);
* `mem_primeHeckeSet_iff_local`: `h ∈ primeHeckeSet Λ ℓ` iff `h` is a unit at every `w ≠ v` and its component at `v`
  satisfies the four conditions in the frame (`IsS`);
* `mem_stabilizer_of_local`: the same for `Λ̂^×`;
* `exists_reps`: the `ℓ + 1` adelic representatives `s t`, `G_t` at `v`, `1` elsewhere
  (`Submodule.exists_units_finiteAdeleEvalAt_eq`, as in `RH.GluedGenus.exists_primeHeckeSet_injective_cosets_vendored`);
* `det_ev_cj`: the determinant of the component at `v` of `x⁻¹ δ x` is `nrd δ` (`det_frame`).
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

namespace RH.EichlerTrace.PartF

open P2MW.S_QuaternionAlgebra_IsOrder_commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime

variable {a b : ℚ}

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-! ## The place over `ℓ` -/

section Place

open P2MW.S_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq.LocalType

theorem resChar_eq {ℓ : ℕ} (hℓ : ℓ.Prime) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((ℓ : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    RH.OggTheorem.resChar v = ℓ :=
  natGenerator_eq hℓ v hv

theorem natGenerator_eq' {ℓ : ℕ} (hℓ : ℓ.Prime) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((ℓ : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    Rat.HeightOneSpectrum.natGenerator v = ℓ :=
  natGenerator_eq hℓ v hv

theorem inv_natCast_mem_of_not_dvd {ℓ : ℕ} (hℓ : ℓ.Prime) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((ℓ : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) (n : ℕ) (hn : ¬ ℓ ∣ n) :
    ((n : v.adicCompletion ℚ))⁻¹ ∈ v.adicCompletionIntegers ℚ := by
  apply inv_natCast_mem_adicCompletionIntegers v n
  rw [← natGenerator_dvd_iff', natGenerator_eq' hℓ v hv]
  exact hn

/-- **The uniformiser datum at the place over `ℓ`.** -/
theorem unif_at {ℓ : ℕ} (hℓ : ℓ.Prime) (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((ℓ : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    Unif (v.adicCompletionIntegers ℚ) ℓ ((ℓ : ℕ) : v.adicCompletion ℚ) := by
  have : CharZero (v.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
  have hL0 : ((ℓ : ℕ) : v.adicCompletion ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hdiv : ∀ x : v.adicCompletion ℚ, (v.adicCompletionIntegers ℚ).valuation x < 1 →
      x * ((ℓ : ℕ) : v.adicCompletion ℚ)⁻¹ ∈ v.adicCompletionIntegers ℚ := by
    intro x hx
    have := RH.OggTheorem.div_mem_of_valuation_lt_one v hx
    rwa [resChar_eq hℓ v hv, div_eq_mul_inv] at this
  refine ⟨natCast_mem _ _, hL0, RH.GluedGenus.inv_natCast_not_mem_adicCompletionIntegers_vendored v ℓ hℓ.ne_zero hv,
    ?_, ?_, ?_⟩
  · intro x hx hxi
    apply hdiv
    have h1 := ((v.adicCompletionIntegers ℚ).valuation_le_one_iff x).2 hx
    refine lt_of_le_of_ne h1 fun h => hxi ?_
    exact ((RH.OggTheorem.valuation_eq_one_iff_mem_inv_mem _ x).mp h).2.2
  · intro x hx
    obtain ⟨n, hn⟩ := RH.OggTheorem.exists_int_valuation_sub_lt_one v hx
    have hℓpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
    refine ⟨(n % (ℓ : ℤ)).toNat, ?_, ?_⟩
    · have h1 := Int.emod_lt_of_pos n hℓpos
      have h2 := Int.emod_nonneg n hℓpos.ne'
      omega
    · have h2 := Int.emod_nonneg n hℓpos.ne'
      have e : (x - (((n % (ℓ : ℤ)).toNat : ℕ) : v.adicCompletion ℚ)) * ((ℓ : ℕ) : v.adicCompletion ℚ)⁻¹ =
          (x - (n : v.adicCompletion ℚ)) * ((ℓ : ℕ) : v.adicCompletion ℚ)⁻¹ + ((n / (ℓ : ℤ) : ℤ) : v.adicCompletion ℚ) := by
        have e1 : (((n % (ℓ : ℤ)).toNat : ℕ) : v.adicCompletion ℚ) = ((n % (ℓ : ℤ) : ℤ) : v.adicCompletion ℚ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg h2]
        have e2 : (n : v.adicCompletion ℚ) = ((ℓ : ℤ) * (n / (ℓ : ℤ)) + n % (ℓ : ℤ) : ℤ) := by
          rw [Int.mul_ediv_add_emod]
        rw [e1, e2]
        push_cast
        field_simp
        ring
      rw [e]
      exact add_mem (hdiv _ hn) (intCast_mem _ _)
  · intro t s hst htl
    rw [← Nat.cast_sub hst.le]
    exact inv_natCast_mem_of_not_dvd hℓ v hv _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

theorem not_mem_of_ne {ℓ : ℕ} (hℓ : ℓ.Prime) {v w : HeightOneSpectrum (𝓞 ℚ)} (hv : ((ℓ : ℕ) : 𝓞 ℚ) ∈ v.asIdeal)
    (hw : w ≠ v) : ((ℓ : ℕ) : 𝓞 ℚ) ∉ w.asIdeal := fun h =>
  hw (Nat.HeightOneSpectrum.eq_of_natCast_prime_mem hℓ h hv)

theorem alg_inv_mem {ℓ : ℕ} (w : HeightOneSpectrum (𝓞 ℚ)) (hw : ((ℓ : ℕ) : 𝓞 ℚ) ∉ w.asIdeal) :
    algebraMap ℚ (w.adicCompletion ℚ) ((ℓ : ℚ)⁻¹) ∈ w.adicCompletionIntegers ℚ := by
  rw [map_inv₀, map_natCast]
  exact inv_natCast_mem_adicCompletionIntegers w ℓ hw

theorem alg_nat_mem (w : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    algebraMap ℚ (w.adicCompletion ℚ) (n : ℚ) ∈ w.adicCompletionIntegers ℚ := by
  rw [map_natCast]; exact natCast_mem _ _

end Place

/-! ## Scalars through the components and the frame -/

section Scalars

theorem ev_smul (w : HeightOneSpectrum (𝓞 ℚ)) (q : ℚ) (x : 𝔸H) :
    Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (q • x) = q • Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w x :=
  map_smul _ q x

theorem smul_eq_tmul_mul (w : HeightOneSpectrum (𝓞 ℚ)) (q : ℚ) (z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) :
    q • z = ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ (w.adicCompletion ℚ) q)) * z := by
  rw [← Algebra.TensorProduct.algebraMap_apply', ← Algebra.smul_def]

theorem smul_mem_localBox (Λ : Submodule ℤ ℍ[ℚ, a, b]) (w : HeightOneSpectrum (𝓞 ℚ)) {q : ℚ}
    (hq : algebraMap ℚ (w.adicCompletion ℚ) q ∈ w.adicCompletionIntegers ℚ)
    {z : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ} (hz : z ∈ Submodule.localBox Λ w) : q • z ∈ Submodule.localBox Λ w := by
  rw [smul_eq_tmul_mul]
  exact HeckeLocal.tmul_one_mul_mem_localBox w hq hz

theorem phi_smul (v : HeightOneSpectrum (𝓞 ℚ))
    (φ : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ ≃+* Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ))
    (hφ : ∀ r : v.adicCompletion ℚ,
      φ ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] r) = r • (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)))
    (q : ℚ) (z : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ) :
    φ (q • z) = (algebraMap ℚ (v.adicCompletion ℚ) q) • φ z := by
  rw [smul_eq_tmul_mul, map_mul, hφ, smul_mul_assoc, one_mul]

theorem ev_inv_mul (w : HeightOneSpectrum (𝓞 ℚ)) (h : (𝔸H)ˣ) :
    Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w ((h⁻¹ : (𝔸H)ˣ) : 𝔸H) * Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (h : 𝔸H) = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]

theorem ev_mul_inv (w : HeightOneSpectrum (𝓞 ℚ)) (h : (𝔸H)ˣ) :
    Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (h : 𝔸H) * Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w ((h⁻¹ : (𝔸H)ˣ) : 𝔸H) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

end Scalars

/-! ## The prime Hecke set and `Λ̂^×`, place by place -/

section Criteria

variable (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) {ℓ : ℕ} (hℓ : ℓ.Prime)
  (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ((ℓ : ℕ) : 𝓞 ℚ) ∈ v.asIdeal)
  (φ : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ ≃+* Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ))
  (hφ : ∀ r : v.adicCompletion ℚ,
    φ ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] r) = r • (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)))
  (h₁ : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ,
    z ∈ Submodule.localBox Λ v ↔ ∀ i j, φ z i j ∈ v.adicCompletionIntegers ℚ)

include hΛ in
theorem mem_box_iff' (x : 𝔸H) :
    x ∈ Submodule.finiteAdeleBox Λ ↔
      ∀ w : HeightOneSpectrum (𝓞 ℚ), Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w x ∈ Submodule.localBox Λ w :=
  Submodule.mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox Λ hΛ.fg hΛ.spanTop x

/-- A unit of the local box at `w`. -/
def UnitAt (w : HeightOneSpectrum (𝓞 ℚ)) (h : (𝔸H)ˣ) : Prop :=
  Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (h : 𝔸H) ∈ Submodule.localBox Λ w ∧
    Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w ((h⁻¹ : (𝔸H)ˣ) : 𝔸H) ∈ Submodule.localBox Λ w

include hΛ hℓ hv φ hφ h₁ in
/-- **The prime Hecke set, place by place.** -/
theorem mem_primeHeckeSet_iff_local (h : (𝔸H)ˣ) :
    h ∈ primeHeckeSet Λ ℓ ↔
      (∀ w, w ≠ v → UnitAt Λ w h) ∧
        IsS (O := v.adicCompletionIntegers ℚ) ((ℓ : ℕ) : v.adicCompletion ℚ)
          (φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (h : 𝔸H)))
          (φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v ((h⁻¹ : (𝔸H)ˣ) : 𝔸H))) := by
  have hb := mem_box_iff' Λ hΛ
  have hcast : algebraMap ℚ (v.adicCompletion ℚ) (ℓ : ℚ) = ((ℓ : ℕ) : v.adicCompletion ℚ) := map_natCast _ _
  have hcasti : algebraMap ℚ (v.adicCompletion ℚ) ((ℓ : ℚ)⁻¹) = ((ℓ : ℕ) : v.adicCompletion ℚ)⁻¹ := by
    rw [map_inv₀, map_natCast]
  rw [mem_primeHeckeSet_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hu : ∀ w, w ≠ v → UnitAt Λ w h := fun w hw => by
      have := HeckeLocal.map_finiteAdeleEvalAt_mem_localBoxUnits_of_mem_primeHeckeSet ℓ ⟨h1, h2, h3, h4⟩ w
        (alg_inv_mem w (not_mem_of_ne hℓ hv hw))
      rw [Submodule.mem_localBoxUnits_iff, Units.coe_map, Units.coe_map_inv] at this
      exact this
    refine ⟨hu, (h₁ _).mp ((hb _).mp h1 v), ?_, ?_, ?_⟩
    · have := (h₁ _).mp ((hb _).mp h2 v)
      rwa [ev_smul, phi_smul v φ hφ, hcast] at this
    · intro hi
      apply h3
      rw [hb]
      intro w
      by_cases hw : w = v
      · subst hw; exact (h₁ _).mpr hi
      · exact (hu w hw).2
    · intro hi
      apply h4
      rw [hb]
      intro w
      by_cases hw : w = v
      · subst hw
        rw [h₁, ev_smul, phi_smul w φ hφ, hcasti]
        exact hi
      · rw [ev_smul]
        exact smul_mem_localBox Λ w (alg_inv_mem w (not_mem_of_ne hℓ hv hw)) (hu w hw).1
  · rintro ⟨hu, hM, hLMi, hnMi, hnM⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hb]
      intro w
      by_cases hw : w = v
      · subst hw; exact (h₁ _).mpr hM
      · exact (hu w hw).1
    · rw [hb]
      intro w
      by_cases hw : w = v
      · subst hw
        rw [h₁, ev_smul, phi_smul w φ hφ, hcast]
        exact hLMi
      · rw [ev_smul]
        exact smul_mem_localBox Λ w (alg_nat_mem w ℓ) (hu w hw).2
    · intro hi
      exact hnMi ((h₁ _).mp ((hb _).mp hi v))
    · intro hi
      apply hnM
      have := (h₁ _).mp ((hb _).mp hi v)
      rwa [ev_smul, phi_smul v φ hφ, hcasti] at this

include hΛ h₁ in
/-- **`Λ̂^×`, place by place.** -/
theorem mem_stabilizer_of_local (u : (𝔸H)ˣ) (hu : ∀ w, w ≠ v → UnitAt Λ w u)
    (hM : IsIntM (v.adicCompletionIntegers ℚ) (φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (u : 𝔸H))))
    (hMi : IsIntM (v.adicCompletionIntegers ℚ) (φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v ((u⁻¹ : (𝔸H)ˣ) : 𝔸H)))) :
    u ∈ Submodule.finiteIdeleStabilizer Λ := by
  rw [IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits Λ hΛ]
  intro w
  rw [Submodule.mem_localBoxUnits_iff, Units.coe_map, Units.coe_map_inv]
  by_cases hw : w = v
  · subst hw; exact ⟨(h₁ _).mpr hM, (h₁ _).mpr hMi⟩
  · exact hu w hw

include hΛ h₁ in
theorem isIntM_of_mem_stabilizer (u : (𝔸H)ˣ) (hu : u ∈ Submodule.finiteIdeleStabilizer Λ) :
    IsIntM (v.adicCompletionIntegers ℚ) (φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (u : 𝔸H))) := by
  rw [IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits Λ hΛ] at hu
  have := hu v
  rw [Submodule.mem_localBoxUnits_iff, Units.coe_map] at this
  exact (h₁ _).mp this.1

end Criteria

/-! ## The representatives -/

section Reps

variable {ℓ : ℕ} (v : HeightOneSpectrum (𝓞 ℚ))
  (φ : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ ≃+* Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ))

/-- **The `ℓ + 1` adelic representatives**: `G_t` at `v`, `1` elsewhere. -/
theorem exists_reps {L : v.adicCompletion ℚ} (hL : L ≠ 0) :
    ∃ s : Fin (ℓ + 1) → (𝔸H)ˣ,
      (∀ t, φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (s t : 𝔸H)) = Gm ℓ L t ∧
        φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (((s t)⁻¹ : (𝔸H)ˣ) : 𝔸H)) = Gi ℓ L t) ∧
      ∀ t, ∀ w, w ≠ v → Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (s t : 𝔸H) = 1 ∧
        Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (((s t)⁻¹ : (𝔸H)ˣ) : 𝔸H) = 1 := by
  classical
  have hs : ∀ t : Fin (ℓ + 1), ∃ β : (𝔸H)ˣ,
      Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (β : 𝔸H) = φ.symm (Gm ℓ L t) ∧
      ∀ w : HeightOneSpectrum (𝓞 ℚ), w ≠ v → Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (β : 𝔸H) = 1 := by
    intro t
    let GU : (Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ))ˣ := ⟨Gm ℓ L t, Gi ℓ L t, Gm_mul_Gi hL t, Gi_mul_Gm hL t⟩
    obtain ⟨β, hβ₁, hβ₂⟩ := Submodule.exists_units_finiteAdeleEvalAt_eq (D := ℍ[ℚ, a, b]) {v}
      (Pi.mulSingle (M := fun w : HeightOneSpectrum (𝓞 ℚ) => (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) v
        (Units.map φ.symm.toRingHom.toMonoidHom GU))
    refine ⟨β, ?_, fun w hw => hβ₂ w (by simpa using hw)⟩
    rw [hβ₁ _ (Finset.mem_singleton_self _), Pi.mulSingle_eq_same]
    rfl
  choose s hsv hsw using hs
  refine ⟨s, fun t => ⟨by rw [hsv t, RingEquiv.apply_symm_apply], ?_⟩, fun t w hw => ⟨hsw t w hw, ?_⟩⟩
  · have h1 : φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (((s t)⁻¹ : (𝔸H)ˣ) : 𝔸H)) * Gm ℓ L t = 1 := by
      rw [← RingEquiv.apply_symm_apply φ (Gm ℓ L t), ← hsv t, ← map_mul, ev_inv_mul, map_one]
    calc φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (((s t)⁻¹ : (𝔸H)ˣ) : 𝔸H))
        = φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (((s t)⁻¹ : (𝔸H)ˣ) : 𝔸H)) * (Gm ℓ L t * Gi ℓ L t) := by
          rw [Gm_mul_Gi hL, Matrix.mul_one]
      _ = Gi ℓ L t := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  · have := ev_inv_mul (a := a) (b := b) w (s t)
    rwa [hsw t w hw, mul_one] at this

end Reps

/-! ## The determinant of `x⁻¹ δ x` at `v` -/

theorem ev_cj (w : HeightOneSpectrum (𝓞 ℚ)) (x : (𝔸H)ˣ) (d : (ℍ[ℚ, a, b])ˣ) :
    Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w ((PartA.cj x d : (𝔸H)ˣ) : 𝔸H) =
      Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w ((x⁻¹ : (𝔸H)ˣ) : 𝔸H) * ((d : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
        Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (x : 𝔸H) := by
  rw [PartA.val_cj, map_mul, map_mul, Submodule.finiteAdeleEvalAt_tmul]
  rfl

theorem det_ev_cj (v : HeightOneSpectrum (𝓞 ℚ))
    (φ : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ ≃+* Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ))
    (hφ : ∀ r : v.adicCompletion ℚ,
      φ ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] r) = r • (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)))
    (x : (𝔸H)ˣ) (d : (ℍ[ℚ, a, b])ˣ) :
    (φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v ((PartA.cj x d : (𝔸H)ˣ) : 𝔸H))).det =
      algebraMap ℚ (v.adicCompletion ℚ) (nrd (d : ℍ[ℚ, a, b])) := by
  rw [ev_cj, map_mul, map_mul, Matrix.det_mul, Matrix.det_mul, det_frame φ hφ]
  have h1 : (φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v ((x⁻¹ : (𝔸H)ˣ) : 𝔸H))).det *
      (φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (x : 𝔸H))).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, ev_inv_mul, map_one, Matrix.det_one]
  calc _ = ((φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v ((x⁻¹ : (𝔸H)ˣ) : 𝔸H))).det *
      (φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (x : 𝔸H))).det) *
        algebraMap ℚ (v.adicCompletion ℚ) (nrd (d : ℍ[ℚ, a, b])) := by ring
    _ = _ := by rw [h1, one_mul]

end RH.EichlerTrace.PartF
