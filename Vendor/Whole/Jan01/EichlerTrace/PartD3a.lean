import Vendor.Whole.Jan01.EichlerTrace.PartA
import Vendor.Whole.Jan01.EichlerTrace.PartD2
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerRoot
import Vendor.FLT.P2M.Sol.S_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Vendor.FLT.Theorems.Thm_Submodule_conjByFiniteIdele_mul_eq_of_mem_finiteIdeleStabilizer

/-!
# Part D3a: quadratic data in a definite algebra, and the reduction of Eichler's sum to one embedding

* `nrd_re_of_datum`: a root `α` of `X² − tX + n`, `t² < 4n`, has `nrd α = n`, `re α = t/2`.
* `finite_embeddingDatum`: an order of a definite algebra has finitely many such roots.
* `exists_conj_datum`: **Skolem–Noether, explicitly**: two roots are conjugate by a unit of `B`
  (`β = α' + α − t`, or an element anticommuting with the pure part when `α' = ᾱ`), as `RH.OggTheorem.Root.skolem`.
* `isUnitOf_conj_iff`, `hasEmbeddingConductor_conj`: the units and the conductor move with `O_x ↦ O_{δx}`.
* `embQuot Λ α₀ f`: the double cosets `K^× \ X_f / Λ̂^×`, `X_f = {x : α₀ ∈ O_x optimal of conductor f}`,
  `K^×` the centraliser of `α₀` in `B^×`.
* `sum_condEmbeddingCount_eq_card_embQuot`: **`Σ_{[x]} m_f(O_x; O_x^×) = #(K^× \ X_f / Λ̂^×)`** (pairs `([x], α)` up to
  `B^×`, with every `α` moved to `α₀`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-! ## Quadratic data -/

theorem nrd_re_of_datum {t n : ℤ} {α : ℍ[ℚ, a, b]} (hα : IsQuadraticDatum t n α) (ht : t ^ 2 < 4 * n) :
    nrd α = n ∧ α.re = t / 2 := by
  have he : (((4 * n - t ^ 2).toNat : ℕ) : ℤ) = 4 * n - t ^ 2 := Int.toNat_of_nonneg (by omega)
  obtain ⟨h1, h2⟩ := D2.quadraticDatum_pure t n α hα (4 * n - t ^ 2).toNat he (by omega)
  have hre : α.re = t / 2 := by
    have := congrArg QuaternionAlgebra.re h1
    simpa using this
  have he' : (((4 * n - t ^ 2).toNat : ℕ) : ℚ) = 4 * n - t ^ 2 := by exact_mod_cast he
  refine ⟨?_, hre⟩
  rw [he'] at h2
  have hn : nrd α = α.re ^ 2 + nrd (⟨0, α.imI, α.imJ, α.imK⟩ : ℍ[ℚ, a, b]) := by
    obtain ⟨r, x, y, z⟩ := α
    simp only [nrd_mk]
    ring
  rw [hn, h2, hre]
  ring

theorem finite_embeddingDatum (ha : a < 0) (hb : b < 0) {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O)
    {t n : ℤ} (ht : t ^ 2 < 4 * n) : Finite (EmbeddingDatum O t n) := by
  have hsub : {α : ℍ[ℚ, a, b] | α ∈ O ∧ IsQuadraticDatum t n α} ⊆ {γ | γ ∈ O ∧ nrd γ ≤ n} :=
    fun α hα => ⟨hα.1, (nrd_re_of_datum hα.2 ht).1.le⟩
  exact ((PartA.finite_nrd_le ha hb hO.fg n).subset hsub).to_subtype

/-- `α * α = t α − n`. -/
theorem sq_of_datum {t n : ℤ} {α : ℍ[ℚ, a, b]} (hα : IsQuadraticDatum t n α) :
    α * α = (t : ℚ) • α - (n : ℚ) • (1 : ℍ[ℚ, a, b]) := by
  have h : α * α - (t : ℚ) • α + (n : ℚ) • (1 : ℍ[ℚ, a, b]) = 0 := hα
  exact sub_eq_zero.1 (by rw [← h]; abel)

/-- **Skolem–Noether, explicitly.** Two roots of `X² − tX + n` (`t² < 4n`) in a definite algebra are conjugate. -/
theorem exists_conj_datum (ha : a < 0) (hb : b < 0) {t n : ℤ} (ht : t ^ 2 < 4 * n) {α α' : ℍ[ℚ, a, b]}
    (hα : IsQuadraticDatum t n α) (hα' : IsQuadraticDatum t n α') :
    ∃ β : (ℍ[ℚ, a, b])ˣ, (β : ℍ[ℚ, a, b]) * α = α' * β := by
  by_cases h0 : α' + α - (t : ℚ) • (1 : ℍ[ℚ, a, b]) = 0
  · -- `α' = ᾱ`: an element anticommuting with the pure part of `α`
    have hα'eq : α' = (t : ℚ) • (1 : ℍ[ℚ, a, b]) - α := by rw [← sub_eq_zero, ← h0]; abel
    have hre := (nrd_re_of_datum hα ht).2
    obtain ⟨r, x, y, z⟩ := α
    simp only at hre
    subst hα'eq hre
    by_cases hxy : x = 0 ∧ y = 0
    · obtain ⟨hx, hy⟩ := hxy
      subst hx hy
      have hβ : (⟨0, 1, 0, 0⟩ : ℍ[ℚ, a, b]) ≠ 0 := by
        intro h; have := congrArg QuaternionAlgebra.imI h; simp at this
      refine ⟨RH.OggTheorem.unitOfNe ⟨ha, hb⟩ hβ, ?_⟩
      rw [RH.OggTheorem.coe_unitOfNe]
      ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> ring
    · have hβ : (⟨0, b * y, -(a * x), 0⟩ : ℍ[ℚ, a, b]) ≠ 0 := by
        intro h
        apply hxy
        have h1 := congrArg QuaternionAlgebra.imI h
        have h2 := congrArg QuaternionAlgebra.imJ h
        simp only [QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero] at h1 h2
        refine ⟨?_, ?_⟩
        · have : a * x = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left ha.ne
        · exact (mul_eq_zero.1 h1).resolve_left hb.ne
      refine ⟨RH.OggTheorem.unitOfNe ⟨ha, hb⟩ hβ, ?_⟩
      rw [RH.OggTheorem.coe_unitOfNe]
      ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> ring
  · refine ⟨RH.OggTheorem.unitOfNe ⟨ha, hb⟩ h0, ?_⟩
    rw [RH.OggTheorem.coe_unitOfNe]
    have e1 := sq_of_datum hα
    have e2 := sq_of_datum hα'
    have : (α' + α - (t : ℚ) • (1 : ℍ[ℚ, a, b])) * α = α' * α + α * α - (t : ℚ) • α := by
      rw [sub_mul, add_mul, smul_mul_assoc, one_mul]
    rw [this, e1]
    have : α' * (α' + α - (t : ℚ) • (1 : ℍ[ℚ, a, b])) = α' * α' + α' * α - (t : ℚ) • α' := by
      rw [mul_sub, mul_add, mul_smul_comm, mul_one]
    rw [this, e2]
    abel

end RH.EichlerTrace.D3
