import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerPlace
import Vendor.FLT.P2M.Sol.S_QuaternionAlgebra_IsMaximalOrder_exists_eq_ofFiniteIdele_of_forall_mul_mem
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_eq_ofFiniteIdele_iff

/-!
# The `𝒪_K`-stable classes are at most the class number

Let `B = ℍ[ℚ, a, b]` be definite and ramified exactly at `p`, `Λ` a maximal order, `ω ∈ B` with `ω² = −p` (`Root`), and
`𝒪_K = ℤ[θ]` the ring of integers of `K = ℚ(√−p)`, embedded by `θ ↦ Θ`. A right ideal `B ∩ xΛ̂` is *stable* when `Θ`
preserves it.

* `relIndex_ne_zero`: two such lattices have finite relative index.
* `Root.key_step`: if `J ⊊ I` are stable then `J ⊆ 𝔩 · I ⊊ I` for a nonzero ideal `𝔩 = (c + dθ, ℓ)` of `𝒪_K`
  (`key_split_place`, `key_ram_place` at the place where the inclusion is strict).
* `Root.exists_eq_idealAct`: if `J ⊆ I` are stable then `J = 𝔠 · I` for a nonzero ideal `𝔠` (induction on the index).
* `Root.exists_idealAct_eq`: any two stable right ideals satisfy `𝔞 · I = 𝔟 · J`.
* `Root.ncard_stableClasses_le`: the classes of `B^× \ B̂^× / Λ̂^×` that contain a stable right ideal number at most the
  class number of `K` (`I ↦ [𝔞][𝔟]⁻¹` is injective, by cancellation of ideals).

On the proof path: with Deuring's correspondence these classes contain the `𝔽_p`-rational supersingular `j`, so their
number bounds the count in Ogg's theorem (`DeuringEichler.lean`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion Pointwise nonZeroDivisors
open IsDedekindDomain NumberField QuaternionAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.OggTheorem

variable {a b : ℚ}

/-! ## Finiteness of the index -/

section Index

variable {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ)

open P2MW.S_QuaternionAlgebra_IsMaximalOrder_exists_eq_ofFiniteIdele_of_forall_mul_mem.DEL2 in
include hΛ in
/-- `M (B ∩ xΛ̂) ⊆ Λ` for some `M ≠ 0`. -/
theorem exists_smul_ofFiniteIdele_le (y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ z ∈ Submodule.ofFiniteIdele Λ y, (M : ℚ) • z ∈ Λ := by
  have hm : ∀ x z : ℍ[ℚ, a, b], x ∈ Λ → z ∈ Λ → x * z ∈ Λ := fun _ _ hx hz => hΛ.mul_mem hx hz
  have hΛ1 : Submodule.ofFiniteIdele Λ 1 = Λ := Submodule.ofFiniteIdele_one Λ hΛ.fg hΛ.spanTop
  obtain ⟨M, hM0, hMy⟩ := exists_natCast_smul_mem_finiteAdeleBox hΛ (y : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)
  refine ⟨M, hM0, fun z hz => ?_⟩
  rw [Submodule.mem_ofFiniteIdele_iff, AddSubgroup.mem_map] at hz
  obtain ⟨t, ht, hzt⟩ := hz
  have hzt' : (y : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) * t = z ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ) := hzt
  rw [← hΛ1, Submodule.mem_ofFiniteIdele_iff, AddSubgroup.mem_map]
  refine ⟨((M : ℚ) • (y : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * t, mul_mem_finiteAdeleBox_of_mul_mem' hm hMy ht, ?_⟩
  show ((1 : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) *
    (((M : ℚ) • (y : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * t) = ((M : ℚ) • z) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)
  rw [Units.val_one, one_mul, smul_mul_assoc, hzt', TensorProduct.smul_tmul']

open P2MW.S_QuaternionAlgebra_IsMaximalOrder_exists_eq_ofFiniteIdele_of_forall_mul_mem.DEL2 in
include hΛ in
/-- `N Λ ⊆ B ∩ xΛ̂` for some `N ≠ 0`. -/
theorem exists_smul_le_ofFiniteIdele (y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ z ∈ Λ, (N : ℚ) • z ∈ Submodule.ofFiniteIdele Λ y := by
  have hm : ∀ x z : ℍ[ℚ, a, b], x ∈ Λ → z ∈ Λ → x * z ∈ Λ := fun _ _ hx hz => hΛ.mul_mem hx hz
  obtain ⟨N, hN0, hNy⟩ := exists_natCast_smul_mem_finiteAdeleBox hΛ
    ((y⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)
  refine ⟨N, hN0, fun z hz => ?_⟩
  rw [Submodule.mem_ofFiniteIdele_iff, AddSubgroup.mem_map]
  refine ⟨((N : ℚ) • ((y⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) *
      (z ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)),
    mul_mem_finiteAdeleBox_of_mul_mem' hm hNy (AddSubgroup.subset_closure ⟨z, hz, 1, fun _ => one_mem _, rfl⟩), ?_⟩
  show (y : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) * (((N : ℚ) •
    ((y⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) *
      (z ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ))) = ((N : ℚ) • z) ⊗ₜ[ℚ] 1
  rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, Units.mul_inv, one_mul, TensorProduct.smul_tmul']

include hΛ in
/-- `B ∩ xΛ̂` is finitely generated. -/
theorem fg_ofFiniteIdele (y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (Submodule.ofFiniteIdele Λ y).FG := by
  obtain ⟨M, hM0, hM⟩ := exists_smul_ofFiniteIdele_le hΛ y
  have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM0
  let f : ℍ[ℚ, a, b] →ₗ[ℤ] ℍ[ℚ, a, b] := (DistribSMul.toLinearMap ℚ ℍ[ℚ, a, b] ((M : ℚ)⁻¹)).restrictScalars ℤ
  refine Submodule.FG.of_le (hΛ.fg.map f) fun z hz => ⟨(M : ℚ) • z, hM z hz, ?_⟩
  show ((M : ℚ)⁻¹) • ((M : ℚ) • z) = z
  rw [smul_smul, inv_mul_cancel₀ hMq, one_smul]

include hΛ in
/-- Some `m ≠ 0` carries `B ∩ xΛ̂` into `B ∩ yΛ̂`. -/
theorem exists_smul_le (x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ z ∈ Submodule.ofFiniteIdele Λ x, (m : ℚ) • z ∈ Submodule.ofFiniteIdele Λ y := by
  obtain ⟨M, hM0, hM⟩ := exists_smul_ofFiniteIdele_le hΛ x
  obtain ⟨N, hN0, hN⟩ := exists_smul_le_ofFiniteIdele hΛ y
  refine ⟨N * M, mul_ne_zero hN0 hM0, fun z hz => ?_⟩
  rw [Nat.cast_mul, mul_smul]
  exact hN _ (hM z hz)

/-- **Finite relative index**: `J ⊆ N` with `m N ⊆ J`, `N` finitely generated. -/
theorem relIndex_ne_zero_of_smul_le {N J : Submodule ℤ ℍ[ℚ, a, b]} (hN : N.FG) (m : ℕ) (hm : m ≠ 0)
    (h : ∀ z ∈ N, (m : ℚ) • z ∈ J) : J.toAddSubgroup.relIndex N.toAddSubgroup ≠ 0 := by
  haveI : Module.Finite ℤ N := Module.Finite.iff_fg.mpr hN
  haveI : NeZero m := ⟨hm⟩
  haveI : Finite (ℤ ⧸ Ideal.span {(m : ℤ)}) :=
    Finite.of_equiv _ (Int.quotientSpanNatEquivZMod m).symm.toEquiv
  haveI : Finite (N ⧸ (⊤ : Submodule ℤ N)) := by
    haveI : Subsingleton (N ⧸ (⊤ : Submodule ℤ N)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  have hfin : Finite (N ⧸ (Ideal.span {(m : ℤ)}) • (⊤ : Submodule ℤ N)) :=
    Submodule.finite_quotient_smul _ ((Submodule.fg_top N).2 hN)
  have hle : (Ideal.span {(m : ℤ)}) • (⊤ : Submodule ℤ N) ≤ J.comap N.subtype := by
    rw [Submodule.smul_le]
    intro r hr n _
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    show ((s * m) • n : N).1 ∈ J
    rw [Submodule.coe_smul, mul_smul]
    have := h n.1 n.2
    rw [Nat.cast_smul_eq_nsmul] at this
    rw [natCast_zsmul]
    exact J.smul_mem s this
  haveI : Finite (N ⧸ J.comap N.subtype) :=
    Finite.of_surjective _ (Submodule.factor_surjective hle)
  have : J.toAddSubgroup.relIndex N.toAddSubgroup = Nat.card (N ⧸ J.comap N.subtype) := rfl
  rw [this]
  exact Nat.card_pos.ne'

end Index

/-! ## The key step -/

section Key

variable {p : ℕ} [hpf : Fact p.Prime] [hp4 : Fact (p % 4 = 1 ∨ p % 4 = 3)]

/-- `ω` in `𝒪_K`: `θ` when `p ≡ 1 mod 4`, `2θ − 1` when `p ≡ 3 mod 4`. -/
noncomputable def omegaO (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 1 ∨ p % 4 = 3)] : 𝓞 (qfield p) :=
  if p % 4 = 3 then ((-1 : ℤ) : 𝓞 (qfield p)) + ((2 : ℤ) : 𝓞 (qfield p)) * qθ p
  else ((0 : ℤ) : 𝓞 (qfield p)) + ((1 : ℤ) : 𝓞 (qfield p)) * qθ p

namespace Root

variable (R : Root a b p)

theorem embO_omegaO : R.embO (omegaO p) = R.root := by
  unfold omegaO
  split_ifs with h3
  · rw [embO_add_mul_qθ, theta]
    simp only [h3, if_true]
    rw [mul_smul_comm]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    rw [two_mul (1 + R.root), ← two_smul ℚ (1 + R.root), smul_smul]
    norm_num
  · rw [embO_add_mul_qθ, theta]
    simp [h3]

theorem omegaO_norm' : ((if p % 4 = 3 then (-1 : ℤ) else 0) ^ 2 + (qt p : ℤ) * (if p % 4 = 3 then (-1 : ℤ) else 0) *
      (if p % 4 = 3 then (2 : ℤ) else 1) + (qn p : ℤ) * (if p % 4 = 3 then (2 : ℤ) else 1) ^ 2) = p := by
  by_cases h3 : p % 4 = 3
  · have h4 : 4 * ((p + 1) / 4) = p + 1 := Nat.mul_div_cancel' (by omega)
    simp only [h3, if_true, qt, qn]
    push_cast
    have : (4 : ℤ) * (((p + 1) / 4 : ℕ) : ℤ) = p + 1 := by exact_mod_cast h4
    linarith
  · simp [h3, qt, qn]

variable {Λ : Submodule ℤ ℍ[ℚ, a, b]}

/-- A stable right ideal is stable locally. -/
theorem conj_theta_mem (hΛ : IsOrder Λ) (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hI : R.IsStable (Submodule.ofFiniteIdele Λ x)) (w : HeightOneSpectrum (𝓞 ℚ)) :
    (((unitAt w x)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
      (R.theta ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
        ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) ∈
      Submodule.localBox Λ w :=
  conj_mem_localBox_of_mul_mem hΛ x ((R.isStable_iff_theta _).1 hI) w

/-- `B ∩ xΛ̂` is a right `Λ`-module. -/
theorem ofFiniteIdele_mul_mem (hΛ : IsOrder Λ) (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    {z : ℍ[ℚ, a, b]} (hz : z ∈ Submodule.ofFiniteIdele Λ x) {l : ℍ[ℚ, a, b]} (hl : l ∈ Λ) :
    z * l ∈ Submodule.ofFiniteIdele Λ x := by
  rw [mem_ofFiniteIdele_iff_forall Λ hΛ.fg hΛ.spanTop] at hz ⊢
  intro w
  have : (z * l) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) = (z ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) * (l ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [this, ← mul_assoc]
  exact RH.FLTLaws.localBox_mul_mem (fun _ hx _ hy => hΛ.mul_mem hx hy) (hz w) (tmul_one_mem_localBox Λ w hl)

theorem natCast_tmul_one (K : Type*) [Field K] [Algebra ℚ K] (n : ℕ) :
    ((n : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : K)) = (n : ℍ[ℚ, a, b] ⊗[ℚ] K) :=
  map_natCast (Algebra.TensorProduct.includeLeftRingHom (R := ℚ) (A := ℍ[ℚ, a, b]) (B := K)) n

variable (hdef : IsDefiniteRamifiedExactlyAt a b p) (hΛ : IsMaximalOrder Λ)

include hdef hΛ in
/-- **The key step.** If `J = B ∩ yΛ̂ ⊊ I = B ∩ xΛ̂` are stable, there is a nonzero ideal `𝔩` of `𝒪_K` with
`J ⊆ 𝔩 · I ⊊ I`. -/
theorem key_step (x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hIx : R.IsStable (Submodule.ofFiniteIdele Λ x)) (hIy : R.IsStable (Submodule.ofFiniteIdele Λ y))
    (hle : Submodule.ofFiniteIdele Λ y ≤ Submodule.ofFiniteIdele Λ x)
    (hne : Submodule.ofFiniteIdele Λ y ≠ Submodule.ofFiniteIdele Λ x) :
    ∃ 𝔩 : Ideal (𝓞 (qfield p)), 𝔩 ≠ ⊥ ∧ Submodule.ofFiniteIdele Λ y ≤ R.idealAct 𝔩 (Submodule.ofFiniteIdele Λ x) ∧
      R.idealAct 𝔩 (Submodule.ofFiniteIdele Λ x) ≠ Submodule.ofFiniteIdele Λ x ∧
      ∃ xL : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        R.idealAct 𝔩 (Submodule.ofFiniteIdele Λ x) = Submodule.ofFiniteIdele Λ xL := by
  classical
  have hΛo := hΛ.isOrder
  obtain ⟨w, hw⟩ := exists_place_of_lt hΛo x y hne hle
  have hlew := inv_mul_mem_localBox_of_le hΛo x y hle w
  -- the local data at `w`
  obtain ⟨r, ℓ, hℓp, hℓw, hb, hc⟩ : ∃ (r : 𝓞 (qfield p)) (ℓ : ℕ), ℓ.Prime ∧ (ℓ : 𝓞 ℚ) ∈ w.asIdeal ∧
      (∀ l ∈ Submodule.localBox Λ w, ∃ l₁ ∈ Submodule.localBox Λ w, ∃ l₂ ∈ Submodule.localBox Λ w,
        ((unitAt w y : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l =
          (R.embO r ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
            ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₁ +
          (ℓ : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
            (((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₂)) ∧
      ¬ ∃ l₁ ∈ Submodule.localBox Λ w, ∃ l₂ ∈ Submodule.localBox Λ w,
        ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
          (R.embO r ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ)) *
            ((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₁ +
          (ℓ : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
            (((unitAt w x : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) * l₂) := by
    by_cases hpw : (p : 𝓞 ℚ) ∈ w.asIdeal
    · obtain ⟨hb, hc⟩ := R.key_ram_place hdef hΛ w hpw x y hlew hw
      refine ⟨omegaO p, p, hpf.out, hpw, ?_, ?_⟩
      · intro l hl
        obtain ⟨l₁, hl₁, heq⟩ := hb l hl
        refine ⟨l₁, hl₁, 0, zero_mem _, ?_⟩
        rw [R.embO_omegaO, heq, mul_zero, mul_zero, add_zero]
      · rw [R.embO_omegaO]; exact hc
    · obtain ⟨c, d, -, hb, hc⟩ := R.key_split_place hdef hΛ w hpw x y (R.conj_theta_mem hΛo x hIx w)
        (R.conj_theta_mem hΛo y hIy w) hlew hw
      refine ⟨(c : 𝓞 (qfield p)) + d * qθ p, resChar w, (Rat.HeightOneSpectrum.primesEquiv w).2,
        (natCast_mem_asIdeal_iff w _).2 dvd_rfl, ?_, ?_⟩
      · rw [R.embO_add_mul_qθ]; exact hb
      · rw [R.embO_add_mul_qθ]; exact hc
  set I := Submodule.ofFiniteIdele Λ x with hIdef
  set 𝔩 : Ideal (𝓞 (qfield p)) := Ideal.span {r, (ℓ : 𝓞 (qfield p))} with h𝔩
  have h𝔩0 : 𝔩 ≠ ⊥ := by
    intro h0
    have hmem : (ℓ : 𝓞 (qfield p)) ∈ 𝔩 := Ideal.subset_span (Set.mem_insert_of_mem r (Set.mem_singleton _))
    rw [h0, Ideal.mem_bot] at hmem
    have : ((ℓ : 𝓞 (qfield p)) : qfield p) = 0 := by rw [hmem]; rfl
    simp only [map_natCast, RingOfIntegers.coe_eq_algebraMap] at this
    exact hℓp.ne_zero (by exact_mod_cast this)
  have hL : R.idealAct 𝔩 I = R.embO r • I ⊔ (ℓ : ℍ[ℚ, a, b]) • I := R.idealAct_span_pair r ℓ hIx
  -- the place `w` is the place of `ℓ`
  have hℓw' : ∀ w' : HeightOneSpectrum (𝓞 ℚ), w' ≠ w → (ℓ : 𝓞 ℚ) ∉ w'.asIdeal := by
    intro w' hw' hmem
    apply hw'
    rw [eq_place_of_mem ℓ hℓp w' hmem, eq_place_of_mem ℓ hℓp w hℓw]
  -- `L = 𝔩 · I` is a right ideal `B ∩ x_L Λ̂`
  have hLle : R.idealAct 𝔩 I ≤ I := R.idealAct_le_self 𝔩 hIx
  have hLmul : ∀ k ∈ R.idealAct 𝔩 I, ∀ l ∈ Λ, k * l ∈ R.idealAct 𝔩 I := by
    intro k hk l hl
    rw [hL] at hk ⊢
    obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 hk
    rw [add_mul]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hu
      rw [smul_eq_mul, mul_assoc]
      exact Submodule.smul_mem_pointwise_smul _ _ _ (ofFiniteIdele_mul_mem hΛo x hv hl)
    · obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hu'
      rw [smul_eq_mul, mul_assoc]
      exact Submodule.smul_mem_pointwise_smul _ _ _ (ofFiniteIdele_mul_mem hΛo x hv hl)
  have hLfull : ∃ n : ℕ, n ≠ 0 ∧ ∀ z ∈ I, (n : ℚ) • z ∈ R.idealAct 𝔩 I := by
    refine ⟨ℓ, hℓp.ne_zero, fun z hz => ?_⟩
    rw [hL]
    refine Submodule.mem_sup_right ?_
    have : (ℓ : ℚ) • z = (ℓ : ℍ[ℚ, a, b]) • z := by
      rw [smul_eq_mul, Root.natCast_eq_smul_one, smul_mul_assoc, one_mul]
    rw [this]
    exact Submodule.smul_mem_pointwise_smul _ _ _ hz
  obtain ⟨xL, hxL⟩ := IsMaximalOrder.exists_eq_ofFiniteIdele_of_forall_mul_mem hpf.out hdef hΛ x _ hLle hLmul hLfull
  refine ⟨𝔩, h𝔩0, ?_, ?_, xL, hxL⟩
  · -- `J ⊆ L`, place by place
    rw [hxL]
    refine le_ofFiniteIdele_of_localBox hΛo xL fun w' => ?_
    rw [← hxL]
    by_cases hw' : w' = w
    · subst hw'
      intro z hz
      rw [mem_localBox_ofFiniteIdele hΛo] at hz
      obtain ⟨l₁, hl₁, l₂, hl₂, heq⟩ := hb _ hz
      rw [← mul_assoc, Units.mul_inv, one_mul] at heq
      rw [heq, hL]
      have hx1 : ((unitAt w' x : (ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ) * l₁ ∈
          Submodule.localBox I w' := by
        rw [mem_localBox_ofFiniteIdele hΛo, ← mul_assoc, Units.inv_mul, one_mul]; exact hl₁
      have hx2 : ((unitAt w' x : (ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ) * l₂ ∈
          Submodule.localBox I w' := by
        rw [mem_localBox_ofFiniteIdele hΛo, ← mul_assoc, Units.inv_mul, one_mul]; exact hl₂
      refine add_mem ?_ ?_
      · rw [mul_assoc]
        exact localBox_mono' w' le_sup_left (tmul_one_mul_mem_localBox_smul w' I _ hx1)
      · rw [← natCast_tmul_one]
        exact localBox_mono' w' le_sup_right (tmul_one_mul_mem_localBox_smul w' I _ hx2)
    · intro z hz
      have hzI := localBox_mono' w' hle hz
      rw [hL]
      refine localBox_mono' w' le_sup_right ?_
      have hv : w'.valuation ℚ ((ℓ : ℚ)⁻¹) ≤ 1 := by
        rw [map_inv₀, valuation_natCast_eq_one_of_notMem w' ℓ (hℓw' w' hw'), inv_one]
      have hz' := ratCast_smul_mem_localBox I w' hzI ((ℓ : ℚ)⁻¹) hv
      have := tmul_one_mul_mem_localBox_smul w' I (ℓ : ℍ[ℚ, a, b]) hz'
      have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓp.ne_zero
      have heq : ((ℓ : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : w'.adicCompletion ℚ)) * ((ℓ : ℚ)⁻¹ • z) = z := by
        rw [natCast_tmul_one, mul_smul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
          inv_mul_cancel₀ hℓ0, one_smul]
      rwa [heq] at this
  · -- `L ≠ I` at the place `w`
    intro hLI
    apply hc
    have hxw := unitAt_mem_localBox_ofFiniteIdele hΛo x w
    rw [← hIdef, ← hLI, hL] at hxw
    obtain ⟨u, hu, u', hu', huu⟩ := exists_of_mem_localBox_sup w _ _ hxw
    obtain ⟨v, hv, rfl⟩ := exists_of_mem_localBox_smul w I _ hu
    obtain ⟨v', hv', rfl⟩ := exists_of_mem_localBox_smul w I _ hu'
    rw [mem_localBox_ofFiniteIdele hΛo] at hv hv'
    refine ⟨_, hv, _, hv', ?_⟩
    conv_lhs => rw [huu]
    rw [natCast_tmul_one, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv_cancel_left]

end Root

end Key

/-! ## Every inclusion of stable right ideals is an ideal -/

section Induction

variable {p : ℕ} [hpf : Fact p.Prime] [hp4 : Fact (p % 4 = 1 ∨ p % 4 = 3)]

namespace Root

variable (R : Root a b p) {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hdef : IsDefiniteRamifiedExactlyAt a b p)
  (hΛ : IsMaximalOrder Λ)

include hdef hΛ in
/-- **An inclusion of stable right ideals is an ideal of `𝒪_K`.** If `B ∩ yΛ̂ ⊆ B ∩ xΛ̂` are stable then
`B ∩ yΛ̂ = 𝔠 · (B ∩ xΛ̂)` for a nonzero ideal `𝔠`: induction on the index with `key_step`. -/
theorem exists_eq_idealAct (x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hIx : R.IsStable (Submodule.ofFiniteIdele Λ x)) (hIy : R.IsStable (Submodule.ofFiniteIdele Λ y))
    (hle : Submodule.ofFiniteIdele Λ y ≤ Submodule.ofFiniteIdele Λ x) :
    ∃ 𝔠 : Ideal (𝓞 (qfield p)), 𝔠 ≠ ⊥ ∧ Submodule.ofFiniteIdele Λ y = R.idealAct 𝔠 (Submodule.ofFiniteIdele Λ x) := by
  have hΛo := hΛ.isOrder
  suffices H : ∀ n : ℕ, ∀ x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      R.IsStable (Submodule.ofFiniteIdele Λ x) → Submodule.ofFiniteIdele Λ y ≤ Submodule.ofFiniteIdele Λ x →
      (Submodule.ofFiniteIdele Λ y).toAddSubgroup.relIndex (Submodule.ofFiniteIdele Λ x).toAddSubgroup = n →
      ∃ 𝔠 : Ideal (𝓞 (qfield p)), 𝔠 ≠ ⊥ ∧
        Submodule.ofFiniteIdele Λ y = R.idealAct 𝔠 (Submodule.ofFiniteIdele Λ x) from H _ x hIx hle rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hIx hle hn
    by_cases heq : Submodule.ofFiniteIdele Λ y = Submodule.ofFiniteIdele Λ x
    · exact ⟨⊤, top_ne_bot, by rw [R.idealAct_top hIx, heq]⟩
    obtain ⟨𝔩, h𝔩, hJL, hLI, xL, hxL⟩ := R.key_step hdef hΛ x y hIx hIy hle heq
    have hIL : R.IsStable (Submodule.ofFiniteIdele Λ xL) := hxL ▸ R.isStable_idealAct _ _
    have hJL' : Submodule.ofFiniteIdele Λ y ≤ Submodule.ofFiniteIdele Λ xL := hxL ▸ hJL
    have hLx : Submodule.ofFiniteIdele Λ xL ≤ Submodule.ofFiniteIdele Λ x := hxL ▸ R.idealAct_le_self 𝔩 hIx
    have hLne : Submodule.ofFiniteIdele Λ xL ≠ Submodule.ofFiniteIdele Λ x := hxL ▸ hLI
    have hmul := AddSubgroup.relIndex_mul_relIndex (Submodule.ofFiniteIdele Λ y).toAddSubgroup
      (Submodule.ofFiniteIdele Λ xL).toAddSubgroup (Submodule.ofFiniteIdele Λ x).toAddSubgroup hJL' hLx
    have h0 : (Submodule.ofFiniteIdele Λ y).toAddSubgroup.relIndex (Submodule.ofFiniteIdele Λ x).toAddSubgroup ≠ 0 := by
      obtain ⟨m, hm0, hm⟩ := exists_smul_le hΛo x y
      exact relIndex_ne_zero_of_smul_le (fg_ofFiniteIdele hΛo x) m hm0 hm
    have h1 : (Submodule.ofFiniteIdele Λ xL).toAddSubgroup.relIndex (Submodule.ofFiniteIdele Λ x).toAddSubgroup ≠ 1 := by
      intro h
      rw [AddSubgroup.relIndex_eq_one] at h
      exact hLne (le_antisymm hLx h)
    have hlt : (Submodule.ofFiniteIdele Λ y).toAddSubgroup.relIndex (Submodule.ofFiniteIdele Λ xL).toAddSubgroup < n := by
      rw [← hn, ← hmul]
      have hpos : 0 < (Submodule.ofFiniteIdele Λ y).toAddSubgroup.relIndex (Submodule.ofFiniteIdele Λ xL).toAddSubgroup := by
        refine Nat.pos_of_ne_zero fun h => h0 ?_
        rw [← hmul, h, zero_mul]
      have hne0 : (Submodule.ofFiniteIdele Λ xL).toAddSubgroup.relIndex (Submodule.ofFiniteIdele Λ x).toAddSubgroup ≠ 0 := by
        intro h; apply h0; rw [← hmul, h, mul_zero]
      have : 2 ≤ (Submodule.ofFiniteIdele Λ xL).toAddSubgroup.relIndex (Submodule.ofFiniteIdele Λ x).toAddSubgroup := by
        omega
      nlinarith
    obtain ⟨𝔠, h𝔠, hJ⟩ := ih _ hlt xL hIL hJL' rfl
    refine ⟨𝔠 * 𝔩, mul_ne_zero h𝔠 h𝔩, ?_⟩
    rw [hJ, ← hxL, R.idealAct_mul]

/-- A unit of `B` from a nonzero element of `K`. -/
noncomputable def unitOf {κ : qfield p} (hκ : κ ≠ 0) : (ℍ[ℚ, a, b])ˣ where
  val := R.emb κ
  inv := R.emb κ⁻¹
  val_inv := by rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
  inv_val := by rw [← map_mul, inv_mul_cancel₀ hκ, map_one]

omit hdef in
include hΛ in
/-- **`K^×` moves the class nowhere.** -/
theorem classSet_mk_eq_of_smul {κ : qfield p} (hκ : κ ≠ 0) (x x' : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (h : Submodule.ofFiniteIdele Λ x' = R.emb κ • Submodule.ofFiniteIdele Λ x) :
    ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x' = ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x := by
  have hΛo := hΛ.isOrder
  have h' : Submodule.ofFiniteIdele Λ x' = R.unitOf hκ • Submodule.ofFiniteIdele Λ x := h
  rw [← Submodule.ofFiniteIdele_diagonal_mul] at h'
  have h2 := (Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff Λ hΛo.fg hΛo.spanTop x' _).mp h'
  refine (DoubleCoset.eq _ _ _ _).mpr ⟨Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (R.unitOf hκ)⁻¹, ⟨_, rfl⟩, _, h2, ?_⟩
  rw [map_inv]
  group

include hdef hΛ in
/-- **Any two stable right ideals are related by ideals**: `𝔞 · I = 𝔟 · J`. -/
theorem exists_idealAct_eq (x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hIx : R.IsStable (Submodule.ofFiniteIdele Λ x)) (hIy : R.IsStable (Submodule.ofFiniteIdele Λ y)) :
    ∃ 𝔞 𝔟 : Ideal (𝓞 (qfield p)), 𝔞 ≠ ⊥ ∧ 𝔟 ≠ ⊥ ∧
      R.idealAct 𝔞 (Submodule.ofFiniteIdele Λ x) = R.idealAct 𝔟 (Submodule.ofFiniteIdele Λ y) := by
  have hΛo := hΛ.isOrder
  obtain ⟨m, hm0, hm⟩ := exists_smul_le hΛo y x
  have hmK : ((m : qfield p)) ≠ 0 := by exact_mod_cast hm0
  set y' := Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (R.unitOf hmK) * y
  have hy' : Submodule.ofFiniteIdele Λ y' = R.emb (m : qfield p) • Submodule.ofFiniteIdele Λ y :=
    Submodule.ofFiniteIdele_diagonal_mul Λ _ y
  have hstab : R.IsStable (Submodule.ofFiniteIdele Λ y') := by rw [hy']; exact R.isStable_smul _ hIy
  have hle : Submodule.ofFiniteIdele Λ y' ≤ Submodule.ofFiniteIdele Λ x := by
    rw [hy']
    intro z hz
    obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    have := hm u hu
    rwa [smul_eq_mul, R.emb_natCast, Root.natCast_eq_smul_one, smul_mul_assoc, one_mul]
  obtain ⟨𝔠, h𝔠, hJ⟩ := R.exists_eq_idealAct hdef hΛ x y' hIx hstab hle
  refine ⟨𝔠, Ideal.span {(m : 𝓞 (qfield p))}, h𝔠, ?_, ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hm0
  · rw [← hJ, hy', R.idealAct_span_singleton _ hIy]
    simp [embO]

end Root

end Induction

/-! ## The count -/

section Count

variable {p : ℕ} [hpf : Fact p.Prime] [hp4 : Fact (p % 4 = 1 ∨ p % 4 = 3)]

namespace Root

variable (R : Root a b p) (Λ : Submodule ℤ ℍ[ℚ, a, b])

/-- The classes of `B^× \ B̂^× / Λ̂^×` containing a right ideal stable under `𝒪_K`. -/
def StableClasses : Set (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
  {c | ∃ x, ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x = c ∧ R.IsStable (Submodule.ofFiniteIdele Λ x)}

variable {Λ} (hdef : IsDefiniteRamifiedExactlyAt a b p) (hΛ : IsMaximalOrder Λ)

include hdef hΛ in
/-- **The stable classes are at most the class number of `K`.** -/
theorem ncard_stableClasses_le : (R.StableClasses Λ).ncard ≤ classNumber (qfield p) := by
  classical
  rcases (R.StableClasses Λ).eq_empty_or_nonempty with h | ⟨c₀, ⟨x₀, -, hx₀⟩⟩
  · rw [h, Set.ncard_empty]; exact Nat.zero_le _
  have hS : ∀ c : R.StableClasses Λ, ∃ x, ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x = c ∧
      R.IsStable (Submodule.ofFiniteIdele Λ x) := fun c => c.2
  choose X hXc hXs using hS
  have hT : ∀ c : R.StableClasses Λ, ∃ 𝔞 𝔟 : Ideal (𝓞 (qfield p)), 𝔞 ≠ ⊥ ∧ 𝔟 ≠ ⊥ ∧
      R.idealAct 𝔞 (Submodule.ofFiniteIdele Λ x₀) = R.idealAct 𝔟 (Submodule.ofFiniteIdele Λ (X c)) :=
    fun c => R.exists_idealAct_eq hdef hΛ x₀ (X c) hx₀ (hXs c)
  choose A Bd hA hB hAB using hT
  let f : R.StableClasses Λ → ClassGroup (𝓞 (qfield p)) := fun c =>
    ClassGroup.mk0 ⟨A c, mem_nonZeroDivisors_of_ne_zero (hA c)⟩ *
      (ClassGroup.mk0 ⟨Bd c, mem_nonZeroDivisors_of_ne_zero (hB c)⟩)⁻¹
  have hf : Function.Injective f := by
    intro c d hcd
    have h1 : ClassGroup.mk0 (⟨A c * Bd d, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (hA c) (hB d))⟩ :
        (Ideal (𝓞 (qfield p)))⁰) =
        ClassGroup.mk0 ⟨A d * Bd c, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (hA d) (hB c))⟩ := by
      have := hcd
      simp only [f] at this
      rw [mul_inv_eq_mul_inv_iff_mul_eq_mul] at this
      have e1 : (⟨A c * Bd d, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (hA c) (hB d))⟩ : (Ideal (𝓞 (qfield p)))⁰) =
          ⟨A c, mem_nonZeroDivisors_of_ne_zero (hA c)⟩ * ⟨Bd d, mem_nonZeroDivisors_of_ne_zero (hB d)⟩ := rfl
      have e2 : (⟨A d * Bd c, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (hA d) (hB c))⟩ : (Ideal (𝓞 (qfield p)))⁰) =
          ⟨A d, mem_nonZeroDivisors_of_ne_zero (hA d)⟩ * ⟨Bd c, mem_nonZeroDivisors_of_ne_zero (hB c)⟩ := rfl
      rw [e1, e2, map_mul, map_mul]
      exact this
    obtain ⟨α, β, hα, hβ, hαβ⟩ := (ClassGroup.mk0_eq_mk0_iff).1 h1
    have hstc := hXs c
    have hstd := hXs d
    have key : R.idealAct (Bd c * Bd d) (R.embO α • Submodule.ofFiniteIdele Λ (X c)) =
        R.idealAct (Bd c * Bd d) (R.embO β • Submodule.ofFiniteIdele Λ (X d)) := by
      calc R.idealAct (Bd c * Bd d) (R.embO α • Submodule.ofFiniteIdele Λ (X c))
          = R.idealAct (Bd c * Bd d) (R.idealAct (Ideal.span {α}) (Submodule.ofFiniteIdele Λ (X c))) := by
            rw [R.idealAct_span_singleton α hstc]
        _ = R.idealAct (Ideal.span {α} * Bd d) (R.idealAct (Bd c) (Submodule.ofFiniteIdele Λ (X c))) := by
            rw [← R.idealAct_mul, ← R.idealAct_mul]; congr 1; ring
        _ = R.idealAct (Ideal.span {α} * (A c * Bd d)) (Submodule.ofFiniteIdele Λ x₀) := by
            rw [← hAB c, ← R.idealAct_mul]; congr 1; ring
        _ = R.idealAct (Ideal.span {β} * (A d * Bd c)) (Submodule.ofFiniteIdele Λ x₀) := by
            rw [hαβ]
        _ = R.idealAct (Ideal.span {β} * Bd c) (R.idealAct (Bd d) (Submodule.ofFiniteIdele Λ (X d))) := by
            rw [← hAB d, ← R.idealAct_mul]; congr 1; ring
        _ = R.idealAct (Bd c * Bd d) (R.idealAct (Ideal.span {β}) (Submodule.ofFiniteIdele Λ (X d))) := by
            rw [← R.idealAct_mul, ← R.idealAct_mul]; congr 1; ring
        _ = R.idealAct (Bd c * Bd d) (R.embO β • Submodule.ofFiniteIdele Λ (X d)) := by
            rw [R.idealAct_span_singleton β hstd]
    have hcancel := R.idealAct_cancel (mul_ne_zero (hB c) (hB d)) (R.isStable_smul _ hstc)
      (R.isStable_smul _ hstd) key
    have hβK : ((β : 𝓞 (qfield p)) : qfield p) ≠ 0 := by exact_mod_cast hβ
    have hαK : ((α : 𝓞 (qfield p)) : qfield p) ≠ 0 := by exact_mod_cast hα
    have hκ : ((β : qfield p))⁻¹ * (α : qfield p) ≠ 0 := mul_ne_zero (inv_ne_zero hβK) hαK
    have hdc : Submodule.ofFiniteIdele Λ (X d) = R.emb (((β : qfield p))⁻¹ * (α : qfield p)) •
        Submodule.ofFiniteIdele Λ (X c) := by
      calc Submodule.ofFiniteIdele Λ (X d) = R.emb (((β : qfield p))⁻¹ * (β : qfield p)) •
            Submodule.ofFiniteIdele Λ (X d) := by rw [inv_mul_cancel₀ hβK, map_one, one_smul]
        _ = R.emb ((β : qfield p))⁻¹ • (R.emb (β : qfield p) • Submodule.ofFiniteIdele Λ (X d)) := by
            rw [map_mul, ← smul_smul]
        _ = R.emb ((β : qfield p))⁻¹ • (R.emb (α : qfield p) • Submodule.ofFiniteIdele Λ (X c)) := by
            rw [← hcancel]
        _ = R.emb (((β : qfield p))⁻¹ * (α : qfield p)) • Submodule.ofFiniteIdele Λ (X c) := by
            rw [map_mul, ← smul_smul]
    have := R.classSet_mk_eq_of_smul hΛ hκ (X c) (X d) hdc
    rw [hXc, hXc] at this
    exact Subtype.ext this.symm
  calc (R.StableClasses Λ).ncard = Nat.card (R.StableClasses Λ) := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card (ClassGroup (𝓞 (qfield p))) := Nat.card_le_card_of_injective f hf
    _ = classNumber (qfield p) := by rw [classNumber, Nat.card_eq_fintype_card]

end Root

end Count

end RH.OggTheorem
