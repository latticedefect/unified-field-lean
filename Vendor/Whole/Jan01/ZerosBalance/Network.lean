import Vendor.Whole.Jan01.ZerosBalance.Eleven
import Vendor.Whole.Dec24.PlaneJoins.BrandtSteps2
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerCount
import Vendor.Whole.Dec15.CdData.ClassFinite
import Vendor.FLT.P2M.Sol.S_CerednikDrinfeld_natCard_subideal_primeHeckeSet_eq_natCard_subgroup_dualPair_of_kernelIdealSet

/-!
# The `ℓ`-Hecke network of every supersingular genus, and no finite potential

Tom, 2027-01-02: "Build 3b" (item 3b of `dag/plans/2027-01-02_balance_open_items_todo.md`). At `11` the network was two
lattices and six arrows found with Sage (join 942). Here it is built for every prime `p`, every maximal order `Λ` of the
definite algebra ramified exactly at `p`, and every prime `ℓ ≠ p`, from FLT's definitions alone.

* **the classes** are FLT's class set of `Λ`; the class `X` carries the lattice `I_X = B ∩ x Λ̂` (`x` its chosen idèle),
  with a `ℤ`-basis (`exists_basis`: `I_X` is finitely generated and spans `B`, `RH.OggTheorem.fg_ofFiniteIdele`,
  `exists_smul_le_ofFiniteIdele`) and its real lattice;
* **the arrows** `X → Y` are FLT's: the lattices `J = B ∩ xhΛ̂`, `h` in the `ℓ`-Hecke set, with `J = d · I_Y`
  (`Arr`). There are as many as the Brandt entry (`RH.PlaneJoins.brandt_counts_ideals`), `ℓ + 1` out of each class
  (`RH.PlaneJoins.classSetHecke_col_sum`);
* **each arrow is a step of the shtuka with `∞` as a leg** (`stepGen`): `L = I_X`, `L' = d I_Y`, `up = 1`,
  `down = [I_X : J]`, scale `1/nrd d`, at which `√c · L'` has the degree of `I_Y`. FLT's `J ⊆ I_X`, `J ≠ I_X`
  (`ofFiniteIdele_mul_le_of_mem_primeHeckeSet`, `ofFiniteIdele_mul_ne_of_mem_primeHeckeSet`) and the injectivity of the
  real embedding give `down > 1`: every arrow loses degree at its finite leg (`degChange_neg`);
* **`no_finite_potential`**: no function on the classes has the finite changes as its differences. It would decrease
  strictly along every arrow, and every class has an arrow out: at a class where it is least, that is impossible.
  With `∞` as a leg the degree is a potential (`RH.ZerosBalance.Hecke.voltage`); **`ss_network`** puts it together.

**Not here.** That `down = ℓ²` exactly (the local index `[Λ̂ : hΛ̂] = ℓ²`); here `1 < down`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ZerosBalance.Network

open RH.CdBalance RH.ZerosBalance.Hecke RH.ZerosBalance.Eleven RH.MeetIntegers.ArakelovTime QuaternionAlgebra
  CerednikDrinfeld
open scoped Quaternion Pointwise TensorProduct

/-! ## 1. Lattices of the quaternions as real lattices -/

section Lattices

variable {a b : ℚ}

theorem realEmbHom_injective (ha : a < 0) (hb : b < 0) : Function.Injective (realEmbHom (a := a) (b := b)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have ha' : (0 : ℝ) < -(a : ℝ) := by have : (a : ℝ) < 0 := by exact_mod_cast ha
                                      linarith
  have hb' : (0 : ℝ) < -(b : ℝ) := by have : (b : ℝ) < 0 := by exact_mod_cast hb
                                      linarith
  have hs : ∀ j, realScale a b j ≠ 0 := by
    intro j
    fin_cases j <;> simp [realScale, Real.sqrt_eq_zero'] <;> nlinarith
  have hr : ∀ j, (basisOneIJK a 0 b).repr x j = 0 := fun j => by
    have h := congrFun hx j
    have h' : realScale a b j * ((basisOneIJK a 0 b).repr x j : ℝ) = 0 := h
    exact_mod_cast (mul_eq_zero.mp h').resolve_left (hs j)
  exact (basisOneIJK a 0 b).repr.injective (by ext j; simp [hr j])

theorem span_realBasis_eq_map (ha : a < 0) (hb : b < 0) (v : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) :
    Submodule.span ℤ (Set.range (realBasis ha hb v hv)) =
      (Submodule.span ℤ (Set.range v)).map (realEmbHom (a := a) (b := b)).toIntLinearMap := by
  rw [Submodule.map_span, range_realBasis, ← Set.range_comp]
  rfl

/-- **A finitely generated lattice spanning `ℍ[ℚ, a, b]` has a `ℤ`-basis of four elements**, a `ℚ`-basis. -/
theorem exists_basis (M : Submodule ℤ ℍ[ℚ, a, b]) (hfg : M.FG) (hsp : Submodule.span ℚ (M : Set ℍ[ℚ, a, b]) = ⊤) :
    ∃ v : Fin 4 → ℍ[ℚ, a, b], Submodule.span ℤ (Set.range v) = M ∧ (coordMatrix v).det ≠ 0 := by
  classical
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hfg
  have : IsAddTorsionFree M := ⟨fun n hn x y hxy => by
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hxy' : n • (x : ℍ[ℚ, a, b]) = n • (y : ℍ[ℚ, a, b]) := by
      have h := congrArg Subtype.val hxy
      simpa using h
    apply Subtype.ext
    calc (x : ℍ[ℚ, a, b]) = ((n : ℚ)⁻¹ * n) • (x : ℍ[ℚ, a, b]) := by rw [inv_mul_cancel₀ hn', one_smul]
      _ = (n : ℚ)⁻¹ • (n • (x : ℍ[ℚ, a, b])) := by rw [mul_smul, Nat.cast_smul_eq_nsmul]
      _ = (n : ℚ)⁻¹ • (n • (y : ℍ[ℚ, a, b])) := by rw [hxy']
      _ = y := by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn', one_smul]⟩
  let bM := Module.Free.chooseBasis ℤ M
  let v' : Module.Free.ChooseBasisIndex ℤ M → ℍ[ℚ, a, b] := fun i => (bM i : ℍ[ℚ, a, b])
  have hspanZ : Submodule.span ℤ (Set.range v') = M := by
    have h := congrArg (Submodule.map M.subtype) bM.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h
    exact h
  have hliZ : LinearIndependent ℤ v' := bM.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
  have hliQ : LinearIndependent ℚ v' := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hliZ
  have hspanQ : ⊤ ≤ Submodule.span ℚ (Set.range v') := by
    rw [← hsp, Submodule.span_le]
    intro x hx
    rw [← hspanZ] at hx
    exact Submodule.span_le_restrictScalars ℤ ℚ _ hx
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = 4 := by
    rw [← QuaternionAlgebra.finrank_eq_four (R := ℚ) (c₁ := a) (c₂ := 0) (c₃ := b),
      Module.finrank_eq_card_basis (Module.Basis.mk hliQ hspanQ)]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨v' ∘ e.symm, ?_, ?_⟩
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hspanZ]
  · have : v' ∘ e.symm = ⇑((Module.Basis.mk hliQ hspanQ).reindex e) := by
      funext i
      simp [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    rw [this]
    exact det_coordMatrix_ne_zero _

end Lattices

/-! ## 2. A step of the shtuka of any index -/

section Step

variable {a b : ℚ} (ha : a < 0) (hb : b < 0)

/-- The index `[L : L']` of the step from the lattice of `v` to that of `γ · w`. -/
def stepIdx (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (hw : (coordMatrix w).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγ : 0 < nrd γ) : ℕ :=
  (Submodule.span ℤ (Set.range (realBasis ha hb (fun k => γ * w k)
    (det_coordMatrix_mulLeft_ne_zero w hw γ hγ.ne')))).toAddSubgroup.relIndex
      (Submodule.span ℤ (Set.range (realBasis ha hb v hv))).toAddSubgroup

theorem stepIdx_ne_zero (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (hw : (coordMatrix w).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγ : 0 < nrd γ) (hmem : ∀ k, γ * w k ∈ Submodule.span ℤ (Set.range v)) :
    stepIdx ha hb v w hv hw γ hγ ≠ 0 := by
  intro h0
  have h := ZLattice.covolume_div_covolume_eq_relIndex _ _ (step_le ha hb v w hv γ
    (det_coordMatrix_mulLeft_ne_zero w hw γ hγ.ne') hmem)
  rw [stepIdx] at h0
  rw [h0, Nat.cast_zero] at h
  have h1 := ZLattice.covolume_pos (Submodule.span ℤ (Set.range (realBasis ha hb (fun k => γ * w k)
    (det_coordMatrix_mulLeft_ne_zero w hw γ hγ.ne'))))
  have h2 := ZLattice.covolume_pos (Submodule.span ℤ (Set.range (realBasis ha hb v hv)))
  have := div_pos h1 h2
  linarith

/-- **A step of the shtuka between two lattices of the quaternions, of any index**: `L` the lattice of `v`, `L'` that of
`γ · w` inside it, its legs the primes of the index `[L : L']`, and the scale `1/nrd γ` at `∞`. -/
def stepGen (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (hw : (coordMatrix w).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγ : 0 < nrd γ) (hmem : ∀ k, γ * w k ∈ Submodule.span ℤ (Set.range v)) :
    InfModification (Fin 4) where
  L := (Submodule.span ℤ (Set.range (realBasis ha hb v hv))).toAddSubgroup
  L' := (Submodule.span ℤ (Set.range (realBasis ha hb (fun k => γ * w k)
    (det_coordMatrix_mulLeft_ne_zero w hw γ hγ.ne')))).toAddSubgroup
  legs := (stepIdx ha hb v w hv hw γ hγ).primeFactors
  legs_prime _ hq := Nat.prime_of_mem_primeFactors hq
  down_ne_zero := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem))]
    exact stepIdx_ne_zero ha hb v w hv hw γ hγ hmem
  up_ne_zero := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem)), AddSubgroup.relIndex_self]
    exact one_ne_zero
  down_legs := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem))]
    exact subset_rfl
  up_legs := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem)), AddSubgroup.relIndex_self]
    simp
  Lz := Submodule.span ℤ (Set.range (realBasis ha hb v hv))
  L'z := Submodule.span ℤ (Set.range (realBasis ha hb (fun k => γ * w k)
    (det_coordMatrix_mulLeft_ne_zero w hw γ hγ.ne')))
  L_eq := rfl
  L'_eq := rfl
  scale := ((nrd γ : ℚ) : ℝ)⁻¹
  scale_pos := inv_pos.mpr (by exact_mod_cast hγ)

theorem stepGen_down_up (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (hw : (coordMatrix w).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγ : 0 < nrd γ) (hmem : ∀ k, γ * w k ∈ Submodule.span ℤ (Set.range v)) :
    (stepGen ha hb v w hv hw γ hγ hmem).down = stepIdx ha hb v w hv hw γ hγ ∧
      (stepGen ha hb v w hv hw γ hγ hmem).up = 1 := by
  constructor
  · dsimp only [RH.AbsoluteShtuka.LegModification.down, stepGen]
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem))]
    rfl
  · dsimp only [RH.AbsoluteShtuka.LegModification.up, stepGen]
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem)), AddSubgroup.relIndex_self]

/-- **At the scale `1/nrd γ`, the end of the step has the degree of `w`'s lattice.** -/
theorem stepGen_finish (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (hw : (coordMatrix w).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγ : 0 < nrd γ) (hmem : ∀ k, γ * w k ∈ Submodule.span ℤ (Set.range v)) :
    arDeg (endLattice (stepGen ha hb v w hv hw γ hγ hmem)) =
      arDeg (Submodule.span ℤ (Set.range (realBasis ha hb w hw))) := by
  have hn : (0 : ℝ) < ((nrd γ : ℚ) : ℝ) := by exact_mod_cast hγ
  rw [arDeg, arDeg, endLattice]
  congr 2
  rw [covolume_scaleLattice]
  change |Real.sqrt (((nrd γ : ℚ) : ℝ))⁻¹| ^ Fintype.card (Fin 4) *
    ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb (fun k => γ * w k)
      (det_coordMatrix_mulLeft_ne_zero w hw γ hγ.ne')))) = _
  have hs : |Real.sqrt (((nrd γ : ℚ) : ℝ))⁻¹| ^ Fintype.card (Fin 4) = ((((nrd γ : ℚ) : ℝ)) ^ 2)⁻¹ := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Fintype.card_fin, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      Real.sq_sqrt (inv_pos.2 hn).le, inv_pow]
  rw [hs, covolume_realBasis_mulLeft ha hb w γ hw, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hn.ne'), one_mul]

/-- A strict inclusion `γ · span w ⊊ span v` is a step with `down > 1`. -/
theorem one_lt_stepIdx (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (hw : (coordMatrix w).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγ : 0 < nrd γ) (hmem : ∀ k, γ * w k ∈ Submodule.span ℤ (Set.range v))
    (hne : Submodule.span ℤ (Set.range fun k => γ * w k) ≠ Submodule.span ℤ (Set.range v)) :
    1 < stepIdx ha hb v w hv hw γ hγ := by
  have h0 := stepIdx_ne_zero ha hb v w hv hw γ hγ hmem
  have h1 : stepIdx ha hb v w hv hw γ hγ ≠ 1 := by
    intro h1
    rw [stepIdx, AddSubgroup.relIndex_eq_one] at h1
    have hle := step_le ha hb v w hv γ (det_coordMatrix_mulLeft_ne_zero w hw γ hγ.ne') hmem
    have heq := le_antisymm (fun x hx => h1 hx) hle
    rw [span_realBasis_eq_map, span_realBasis_eq_map] at heq
    exact hne (Submodule.map_injective_of_injective
      (f := (realEmbHom (a := a) (b := b)).toIntLinearMap) (realEmbHom_injective ha hb) heq.symm)
  omega

end Step

/-! ## 3. The network of the class set at `ℓ` -/

section Network

variable {p : ℕ} [Fact p.Prime] {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
  (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ) (ℓ : ℕ)

/-- The stabilizer of `Λ̂`. -/
abbrev U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ)ˣ :=
  Submodule.finiteIdeleStabilizer Λ

/-- The lattice `I_X = B ∩ x Λ̂` of a class, at its chosen idèle. -/
def idl (X : ClassSet (U Λ)) : Submodule ℤ ℍ[ℚ, a, b] := Submodule.ofFiniteIdele Λ X.out

include hΛ in
theorem idl_span (X : ClassSet (U Λ)) : Submodule.span ℚ (idl Λ X : Set ℍ[ℚ, a, b]) = ⊤ := by
  obtain ⟨N, hN0, hN⟩ := RH.OggTheorem.exists_smul_le_ofFiniteIdele hΛ.isOrder X.out
  rw [eq_top_iff, ← hΛ.isOrder.spanTop, Submodule.span_le]
  intro z hz
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have e : z = (N : ℚ)⁻¹ • ((N : ℚ) • z) := by rw [smul_smul, inv_mul_cancel₀ hNq, one_smul]
  rw [SetLike.mem_coe, e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hN z hz))

include hΛ in
theorem exists_basis_idl (X : ClassSet (U Λ)) :
    ∃ v : Fin 4 → ℍ[ℚ, a, b], Submodule.span ℤ (Set.range v) = idl Λ X ∧ (coordMatrix v).det ≠ 0 :=
  exists_basis _ (RH.OggTheorem.fg_ofFiniteIdele hΛ.isOrder X.out) (idl_span Λ hΛ X)

/-- A `ℤ`-basis of `I_X`. -/
def bas (X : ClassSet (U Λ)) : Fin 4 → ℍ[ℚ, a, b] := (exists_basis_idl Λ hΛ X).choose

theorem span_bas (X : ClassSet (U Λ)) : Submodule.span ℤ (Set.range (bas Λ hΛ X)) = idl Λ X :=
  (exists_basis_idl Λ hΛ X).choose_spec.1

theorem det_bas (X : ClassSet (U Λ)) : (coordMatrix (bas Λ hΛ X)).det ≠ 0 :=
  (exists_basis_idl Λ hΛ X).choose_spec.2

/-- **The arrows `X → Y` at `ℓ`**: FLT's lattices `J = B ∩ xhΛ̂`, `h` in the `ℓ`-Hecke set, in the class of `Y`. -/
def Arr (X Y : ClassSet (U Λ)) : Type :=
  {J : Submodule ℤ ℍ[ℚ, a, b] // (∃ h ∈ primeHeckeSet Λ ℓ, J = Submodule.ofFiniteIdele Λ (X.out * h)) ∧
    ∃ d : (ℍ[ℚ, a, b])ˣ, J = d • Submodule.ofFiniteIdele Λ Y.out}

/-- All the arrows. -/
abbrev E : Type := Σ X : ClassSet (U Λ), Σ Y : ClassSet (U Λ), Arr Λ ℓ X Y

/-- The unit `d` of an arrow, `J = d · I_Y`. -/
def arrD (e : E Λ ℓ) : (ℍ[ℚ, a, b])ˣ := e.2.2.2.2.choose

theorem arr_eq (e : E Λ ℓ) : e.2.2.1 = arrD Λ ℓ e • idl Λ e.2.1 := e.2.2.2.2.choose_spec

include hΛ in
theorem arr_le (e : E Λ ℓ) : e.2.2.1 ≤ idl Λ e.1 := by
  obtain ⟨h, hh, hJ⟩ := e.2.2.2.1
  rw [hJ]
  exact P2MW.S_CerednikDrinfeld_natCard_subideal_primeHeckeSet_eq_natCard_subgroup_dualPair_of_kernelIdealSet.CerednikDrinfeld.E7b.ofFiniteIdele_mul_le_of_mem_primeHeckeSet
    hΛ.isOrder _ hh

include hΛ in
theorem arr_ne (e : E Λ ℓ) : e.2.2.1 ≠ idl Λ e.1 := by
  obtain ⟨h, hh, hJ⟩ := e.2.2.2.1
  rw [hJ]
  exact P2MW.S_CerednikDrinfeld_natCard_subideal_primeHeckeSet_eq_natCard_subgroup_dualPair_of_kernelIdealSet.CerednikDrinfeld.E7b.ofFiniteIdele_mul_ne_of_mem_primeHeckeSet
    hΛ.isOrder _ hh

include hdef in
theorem nrd_arrD (e : E Λ ℓ) : 0 < nrd ((arrD Λ ℓ e : ℍ[ℚ, a, b])) :=
  RH.CdBalance.nrd_pos_of_ne_zero hdef.neg_left hdef.neg_right (arrD Λ ℓ e).ne_zero

theorem span_arr (e : E Λ ℓ) :
    Submodule.span ℤ (Set.range fun k => (arrD Λ ℓ e : ℍ[ℚ, a, b]) * bas Λ hΛ e.2.1 k) = e.2.2.1 := by
  rw [arr_eq, ← span_bas Λ hΛ]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.smul_mem_pointwise_smul (bas Λ hΛ e.2.1 k) (arrD Λ ℓ e) _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have h := Submodule.mem_map_of_mem (f := LinearMap.mulLeft ℤ ((arrD Λ ℓ e : ℍ[ℚ, a, b]))) hy
    rw [Submodule.map_span, ← Set.range_comp] at h
    exact h

include hΛ in
theorem arr_mem (e : E Λ ℓ) (k : Fin 4) :
    (arrD Λ ℓ e : ℍ[ℚ, a, b]) * bas Λ hΛ e.2.1 k ∈ Submodule.span ℤ (Set.range (bas Λ hΛ e.1)) := by
  rw [span_bas]
  refine arr_le Λ hΛ ℓ e ?_
  rw [← span_arr Λ hΛ ℓ e]
  exact Submodule.subset_span ⟨k, rfl⟩

/-- **The arrow `e` as a step of the shtuka with `∞` as a leg**: `L = I_X`, `L' = d I_Y`, scale `1/nrd d`. -/
def arrow (e : E Λ ℓ) : InfModification (Fin 4) :=
  stepGen hdef.neg_left hdef.neg_right (bas Λ hΛ e.1) (bas Λ hΛ e.2.1) (det_bas Λ hΛ _) (det_bas Λ hΛ _)
    (arrD Λ ℓ e) (nrd_arrD hdef Λ ℓ e) (arr_mem Λ hΛ ℓ e)

/-- **The `ℓ`-Hecke network of the class set of `Λ`**, on the lattices `I_X`. -/
def net : HeckeNetwork (Fin 4) (ClassSet (U Λ)) (E Λ ℓ) where
  src e := e.1
  tgt e := e.2.1
  lat X := Submodule.span ℤ (Set.range (realBasis hdef.neg_left hdef.neg_right (bas Λ hΛ X) (det_bas Λ hΛ X)))
  arrow := arrow hdef Λ hΛ ℓ
  start _ := rfl
  finish e := stepGen_finish _ _ _ _ _ _ _ _ _

/-- **Every arrow loses degree at its finite leg**: `up = 1`, `down = [I_X : J] > 1`. -/
theorem down_up (e : E Λ ℓ) : (arrow hdef Λ hΛ ℓ e).up = 1 ∧ 1 < (arrow hdef Λ hΛ ℓ e).down := by
  obtain ⟨hd, hu⟩ := stepGen_down_up hdef.neg_left hdef.neg_right (bas Λ hΛ e.1) (bas Λ hΛ e.2.1) (det_bas Λ hΛ _)
    (det_bas Λ hΛ _) (arrD Λ ℓ e) (nrd_arrD hdef Λ ℓ e) (arr_mem Λ hΛ ℓ e)
  refine ⟨hu, ?_⟩
  rw [arrow, hd]
  refine one_lt_stepIdx _ _ _ _ _ _ _ _ (arr_mem Λ hΛ ℓ e) ?_
  rw [span_arr, span_bas]
  exact arr_ne Λ hΛ ℓ e

theorem degChange_neg (e : E Λ ℓ) : (arrow hdef Λ hΛ ℓ e).degChange < 0 := by
  obtain ⟨hu, hd⟩ := down_up hdef Λ hΛ ℓ e
  rw [RH.AbsoluteShtuka.LegModification.degChange, hu, Nat.cast_one, Real.log_one, zero_sub, neg_lt_zero]
  exact Real.log_pos (by exact_mod_cast hd)

include hΛ in
/-- **The arrows are counted by the Brandt matrix**: `#(X → Y)` is FLT's `(Y, X)` entry at `ℓ`. -/
theorem card_arr (X Y : ClassSet (U Λ)) :
    (Nat.card (Arr Λ ℓ X Y) : ℤ) = classSetHeckeMatrix (U Λ) (primeHeckeSet Λ ℓ) Y X := by
  have h := RH.PlaneJoins.brandt_counts_ideals hΛ.isOrder ℓ X.out Y.out
  have hX : ClassSet.mk (U Λ) X.out = X := DoubleCoset.out_eq' _ _ _
  have hY : ClassSet.mk (U Λ) Y.out = Y := DoubleCoset.out_eq' _ _ _
  rw [hX, hY] at h
  rw [h]
  rfl

include hdef hΛ in
/-- **`ℓ + 1` arrows out of each class**, `ℓ ≠ p`. -/
theorem exists_arr [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (X : ClassSet (U Λ)) : ∃ Y, Nonempty (Arr Λ ℓ X Y) := by
  classical
  letI : Fintype (ClassSet (U Λ)) := RH.CdData.fintypeClassSet hdef.neg_left hdef.neg_right Λ hΛ.isOrder
  letI := Classical.decEq (AlgebraicClosure (ZMod p))
  have hcol := RH.PlaneJoins.classSetHecke_col_sum (AlgebraicClosure (ZMod p)) p hdef Λ hΛ ℓ hℓ X
  have hne : ∑ Y, classSetHeckeMatrix (U Λ) (primeHeckeSet Λ ℓ) Y X ≠ 0 := by
    rw [hcol]; positivity
  obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨Y, (Nat.card_ne_zero.mp ?_).1⟩
  intro h0
  apply hY
  rw [← card_arr Λ hΛ ℓ X Y, h0, Nat.cast_zero]

include hdef in
/-- **No finite potential on the network of the class set at `ℓ`**: no function on the classes has the finite changes of
the arrows as its differences. -/
theorem no_finite_potential [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    ¬ ∃ φ : ClassSet (U Λ) → ℝ, ∀ e, ((net hdef Λ hΛ ℓ).arrow e).degChange =
      φ ((net hdef Λ hΛ ℓ).tgt e) - φ ((net hdef Λ hΛ ℓ).src e) := by
  rintro ⟨φ, hφ⟩
  letI : Fintype (ClassSet (U Λ)) := RH.CdData.fintypeClassSet hdef.neg_left hdef.neg_right Λ hΛ.isOrder
  haveI : Nonempty (ClassSet (U Λ)) := ⟨ClassSet.mk _ 1⟩
  obtain ⟨X, -, hX⟩ := Finset.exists_min_image Finset.univ φ Finset.univ_nonempty
  obtain ⟨Y, ⟨J⟩⟩ := exists_arr hdef Λ hΛ ℓ hℓ X
  have h := hφ ⟨X, Y, J⟩
  have hneg := degChange_neg hdef Λ hΛ ℓ ⟨X, Y, J⟩
  have hXY := hX Y (Finset.mem_univ _)
  change (arrow hdef Λ hΛ ℓ ⟨X, Y, J⟩).degChange = φ Y - φ X at h
  linarith

include hdef in
/-- **The supersingular network at every `p` and every `ℓ ≠ p`.** On FLT's class set of a maximal order of the definite
algebra ramified at `p`, with the lattices `I_X = B ∩ xΛ̂` and FLT's arrows at `ℓ` (as many as the Brandt entry, `ℓ + 1`
out of each class): with `∞` as a leg the degree is a potential (`voltage`); every arrow loses degree at its finite leg;
and the finite changes have no potential. -/
theorem ss_network [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    (∀ e, (net hdef Λ hΛ ℓ).change e = (net hdef Λ hΛ ℓ).deg e.2.1 - (net hdef Λ hΛ ℓ).deg e.1) ∧
      (∀ X Y, (Nat.card (Arr Λ ℓ X Y) : ℤ) = classSetHeckeMatrix (U Λ) (primeHeckeSet Λ ℓ) Y X) ∧
      (∀ X, ∃ Y, Nonempty (Arr Λ ℓ X Y)) ∧
      (∀ e, ((net hdef Λ hΛ ℓ).arrow e).up = 1 ∧ 1 < ((net hdef Λ hΛ ℓ).arrow e).down ∧
        ((net hdef Λ hΛ ℓ).arrow e).degChange < 0) ∧
      ¬ ∃ φ : ClassSet (U Λ) → ℝ, ∀ e, ((net hdef Λ hΛ ℓ).arrow e).degChange =
        φ ((net hdef Λ hΛ ℓ).tgt e) - φ ((net hdef Λ hΛ ℓ).src e) :=
  ⟨fun e => by rw [HeckeNetwork.change, degChangeInf_eq_arDeg, (net hdef Λ hΛ ℓ).finish, (net hdef Λ hΛ ℓ).start]; rfl,
    card_arr Λ hΛ ℓ, exists_arr hdef Λ hΛ ℓ hℓ,
    fun e => ⟨(down_up hdef Λ hΛ ℓ e).1, (down_up hdef Λ hΛ ℓ e).2, degChange_neg hdef Λ hΛ ℓ e⟩,
    no_finite_potential hdef Λ hΛ ℓ hℓ⟩

end Network

end RH.ZerosBalance.Network
