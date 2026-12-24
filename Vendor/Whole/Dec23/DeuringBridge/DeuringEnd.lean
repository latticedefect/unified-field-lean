import Vendor.Whole.Dec14.OggShtuka.OggDeuring
import Vendor.Whole.Dec15.CdData.ClassFinite
import Vendor.Whole.Dec15.CdData.HePlace
import Vendor.Whole.Dec15.CdData.HeSupersingular
import Vendor.Whole.Dec14.CdBalance.CdGammaTwo
import Vendor.Nov06.MaximalLam1
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsMaximalOrder_conjByFiniteIdele
import Definitions.Def_U64_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Definitions.Def_U64_ModularCurve_ssPlaces_finite

/-!
# Deuring both ways: the endomorphism ring of every supersingular curve is a maximal order

`RH.OggShtuka.DeuringEnd` (every supersingular curve's endomorphism ring is a maximal order of the definite algebra
ramified at `p`) follows from the Fermat tree's statements already in the record:

* `DeuringEvery` (every maximal order is the endomorphism ring of a supersingular curve `X₀`);
* the Čerednik–Drinfeld class-set matching at level one (`Φ₁ : ClassSet ≃ ssPlaces`, and every curve `W` with
  `j(W) = Φ₁(x)(j)` has endomorphism ring the local conjugate `x Λ x⁻¹`);
* finiteness of the supersingular places.

The steps:

* **a maximal order exists in every `ℍ[ℚ, a, b]`, `a, b ≠ 0`** (`exists_isMaximalOrder`): `Λ₀ = ℤ⟨1, ui, wj, uwk⟩` with
  `u, w` the denominators of `a, b` is an order (`isOrder_baseOrder`); an order `Λ ⊇ Λ₀` has integral traces
  (`RH.CdBalance.trd_nrd_int_gen`), so the traces of `y`, `y·ui`, `y·wj`, `y·uwk` put `K y` in `Λ₀`, `K = (2AB)²`,
  `A = au²`, `B = bw²` (`smul_mem_baseOrder`); between `Λ₀` and `K⁻¹Λ₀` there are finitely many lattices
  (`RH.CdData.finite_overlattices`), so a maximal one among the orders is a maximal order;
* **a supersingular curve has a supersingular `j`** (`mem_ssJSet_of_supersingular`): every curve with the same `j` is a
  change of variables of it;
* **the door** (`deuringEnd_of_flt`): take a maximal order `Λ`, `DeuringEvery`'s `X₀`, the matching `Φ₁`; the level-one
  moduli place of `X` is a supersingular place with `V(j) = j(X)` (`RH.CdData.exists_ssPlace_of_moduliPlace_one`),
  `V = Φ₁(x)`, and the matching gives `End(X) ≅ x Λ x⁻¹`, a maximal order (the Fermat tree's
  `IsMaximalOrder.conjByFiniteIdele`).

So `OggRings` needs only `OggCurves`, `DeuringFrobenius` and the Fermat tree's statements (`oggRings_of_flt`). The
capstone is `deuring_both_ways`.
-/

set_option autoImplicit false

noncomputable section

open scoped Quaternion
open QuaternionAlgebra

namespace RH.OggShtuka

/-! ## 1. The order `ℤ⟨1, ui, wj, uwk⟩` -/

section BaseOrder

variable (a b : ℚ)

/-- The generators `1, u i, w j, u w k` of `ℍ[ℚ, a, b]`. -/
def baseGen (u w : ℚ) : Fin 4 → ℍ[ℚ, a, b] :=
  ![1, ⟨0, u, 0, 0⟩, ⟨0, 0, w, 0⟩, ⟨0, 0, 0, u * w⟩]

/-- **`Λ₀ = ℤ⟨1, ui, wj, uwk⟩`.** -/
def baseOrder (u w : ℚ) : Submodule ℤ ℍ[ℚ, a, b] := Submodule.span ℤ (Set.range (baseGen a b u w))

variable {a b}

theorem baseGen_comb (u w : ℚ) (c : Fin 4 → ℤ) :
    ∑ i, c i • baseGen a b u w i = (⟨c 0, u * c 1, w * c 2, u * w * c 3⟩ : ℍ[ℚ, a, b]) := by
  rw [Fin.sum_univ_four]
  ext <;> simp [baseGen] <;> ring

/-- Membership in `Λ₀`: `x = r + s(ui) + t(wj) + v(uwk)` with `r, s, t, v ∈ ℤ`. -/
theorem mem_baseOrder {u w : ℚ} {x : ℍ[ℚ, a, b]} :
    x ∈ baseOrder a b u w ↔ ∃ r s t v : ℤ, x = (⟨r, u * s, w * t, u * w * v⟩ : ℍ[ℚ, a, b]) := by
  rw [baseOrder, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, c 2, c 3, baseGen_comb u w c⟩
  · rintro ⟨r, s, t, v, rfl⟩
    refine ⟨![r, s, t, v], ?_⟩
    rw [baseGen_comb]
    simp

/-- **`Λ₀` is an order** when `u, w ≠ 0` and `A = au²`, `B = bw²` are integers. -/
theorem isOrder_baseOrder {u w : ℚ} (hu : u ≠ 0) (hw : w ≠ 0) (A B : ℤ) (hA : a * u ^ 2 = A)
    (hB : b * w ^ 2 = B) : IsOrder (baseOrder a b u w) where
  one_mem := mem_baseOrder.2 ⟨1, 0, 0, 0, by ext <;> simp⟩
  mul_mem := by
    intro x y hx hy
    obtain ⟨r, s, t, v, rfl⟩ := mem_baseOrder.1 hx
    obtain ⟨r', s', t', v', rfl⟩ := mem_baseOrder.1 hy
    refine mem_baseOrder.2 ⟨r * r' + A * s * s' + B * t * t' - A * B * v * v',
      r * s' + s * r' - B * t * v' + B * v * t', r * t' + A * s * v' + t * r' - A * v * s',
      r * v' + s * t' - t * s' + v * r', ?_⟩
    ext <;> simp <;> (try rw [← hA]) <;> (try rw [← hB]) <;> ring
  spanTop := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x.re • (1 : ℍ[ℚ, a, b]) + (x.imI / u) • (⟨0, u, 0, 0⟩ : ℍ[ℚ, a, b]) +
        (x.imJ / w) • (⟨0, 0, w, 0⟩ : ℍ[ℚ, a, b]) + (x.imK / (u * w)) • (⟨0, 0, 0, u * w⟩ : ℍ[ℚ, a, b]) := by
      ext <;> simp <;> field_simp
    rw [hx]
    have hg : ∀ i, baseGen a b u w i ∈ Submodule.span ℚ (baseOrder a b u w : Set ℍ[ℚ, a, b]) :=
      fun i => Submodule.subset_span (Submodule.subset_span ⟨i, rfl⟩)
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (hg 0)) (Submodule.smul_mem _ _ (hg 1)))
      (Submodule.smul_mem _ _ (hg 2))) (Submodule.smul_mem _ _ (hg 3))
  fg := Submodule.fg_span (Set.finite_range _)

/-- **An order containing `Λ₀` lies in `K⁻¹ Λ₀`**, `K = (2AB)²`: the traces of `y`, `y·ui`, `y·wj`, `y·uwk` are
integers. -/
theorem smul_mem_baseOrder {u w : ℚ} (A B : ℤ) (hA : a * u ^ 2 = A) (hB : b * w ^ 2 = B)
    {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) (hle : baseOrder a b u w ≤ Λ) {y : ℍ[ℚ, a, b]} (hy : y ∈ Λ) :
    ((2 * A * B) ^ 2 : ℚ) • y ∈ baseOrder a b u w := by
  have hint : ∀ z ∈ Λ, ∃ n : ℤ, 2 * z.re = n := fun z hz =>
    (RH.CdBalance.trd_nrd_int_gen z (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ hz)).1
  have hg : ∀ i, baseGen a b u w i ∈ Λ := fun i => hle (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨n0, h0⟩ := hint y hy
  obtain ⟨n1, h1⟩ := hint _ (hΛ.mul_mem hy (hg 1))
  obtain ⟨n2, h2⟩ := hint _ (hΛ.mul_mem hy (hg 2))
  obtain ⟨n3, h3⟩ := hint _ (hΛ.mul_mem hy (hg 3))
  simp only [baseGen] at h1 h2 h3
  simp at h1 h2 h3
  refine mem_baseOrder.2 ⟨2 * A ^ 2 * B ^ 2 * n0, 2 * A * B ^ 2 * n1, 2 * A ^ 2 * B * n2, -(2 * A * B * n3), ?_⟩
  ext <;> simp <;> (try rw [← h0]) <;> (try rw [← h1]) <;> (try rw [← h2]) <;> (try rw [← h3]) <;>
    (try rw [← hA]) <;> (try rw [← hB]) <;> ring

end BaseOrder

/-! ## 2. A maximal order exists -/

/-- **Every `ℍ[ℚ, a, b]` with `a, b ≠ 0` has a maximal order.** On the proof path: `DeuringEvery` and the
Čerednik–Drinfeld matching start from a maximal order of the definite algebra ramified at `p`. -/
theorem exists_isMaximalOrder (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ := by
  classical
  set u : ℚ := (a.den : ℚ)
  set w : ℚ := (b.den : ℚ)
  have hu : u ≠ 0 := by simp [u]
  have hw : w ≠ 0 := by simp [w]
  have hA : a * u ^ 2 = ((a.num * a.den : ℤ) : ℚ) := by
    push_cast
    rw [pow_two, ← mul_assoc, Rat.mul_den_eq_num]
  have hB : b * w ^ 2 = ((b.num * b.den : ℤ) : ℚ) := by
    push_cast
    rw [pow_two, ← mul_assoc, Rat.mul_den_eq_num]
  set A : ℤ := a.num * a.den
  set B : ℤ := b.num * b.den
  have hA0 : A ≠ 0 := mul_ne_zero (Rat.num_ne_zero.2 ha) (by exact_mod_cast a.den_ne_zero)
  have hB0 : B ≠ 0 := mul_ne_zero (Rat.num_ne_zero.2 hb) (by exact_mod_cast b.den_ne_zero)
  set K : ℕ := (2 * A * B).natAbs ^ 2
  have hK : ((K : ℕ) : ℚ) = ((2 * A * B) ^ 2 : ℚ) := by
    have : ((K : ℕ) : ℤ) = (2 * A * B) ^ 2 := by simp only [K, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    exact_mod_cast this
  have hK0 : 0 < K := by
    have : 2 * A * B ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hA0) hB0
    positivity
  set Λ₀ := baseOrder a b u w
  have hO₀ : IsOrder Λ₀ := isOrder_baseOrder hu hw A B hA hB
  set S := {L' : Submodule ℤ ℍ[ℚ, a, b] | Submodule.span ℤ (Set.range (baseGen a b u w)) ≤ L' ∧
      ∀ y ∈ L', (K : ℚ) • y ∈ Submodule.span ℤ (Set.range (baseGen a b u w))}
  have hS : S.Finite := RH.CdData.finite_overlattices (baseGen a b u w) K hK0
  set T := {Λ : Submodule ℤ ℍ[ℚ, a, b] | Λ ∈ S ∧ IsOrder Λ}
  have hT : T.Finite := hS.subset fun _ h => h.1
  have hmemT : ∀ Λ : Submodule ℤ ℍ[ℚ, a, b], IsOrder Λ → Λ₀ ≤ Λ → Λ ∈ T := fun Λ hΛ hle =>
    ⟨⟨hle, fun y hy => by rw [hK]; exact smul_mem_baseOrder A B hA hB hΛ hle hy⟩, hΛ⟩
  obtain ⟨M, hM⟩ := hT.exists_maximal ⟨Λ₀, hmemT Λ₀ hO₀ le_rfl⟩
  refine ⟨M, hM.1.2, fun Λ' hΛ' hle => le_antisymm ?_ hle⟩
  exact hM.2 (hmemT Λ' hΛ' (hM.1.1.1.trans hle)) hle

/-! ## 3. Deuring both ways -/

section Curves

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- **A supersingular curve has a supersingular `j`**: every curve with the same `j` is a change of variables of it, and
has the same points. -/
theorem mem_ssJSet_of_supersingular (p : ℕ) (X : WeierstrassCurve κ) [X.IsElliptic]
    (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0) : X.j ∈ ModularCurve.ssJSet p κ := by
  intro W _ hj P hP
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq X W hj.symm
  subst hC
  obtain ⟨e, -⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange X C
  have h0 := hss (e.symm P) (by rw [← map_nsmul, hP, map_zero])
  rw [← e.apply_symm_apply P, h0, map_zero]

end Curves

/-- **Deuring, the other half, from the Fermat tree's statements.** `DeuringEvery`, the Čerednik–Drinfeld matching at
level one and finiteness of the supersingular places give `DeuringEnd`: over an algebraically closed field algebraic
over `𝔽_p`, the endomorphism ring of every supersingular curve is matched with a maximal order of the definite algebra
ramified exactly at `p`. On the proof path: it is the node `DeuringEnd` of `oggRings_of_deuring`. -/
theorem deuringEnd_of_flt (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0}) : DeuringEnd := by
  intro p _ κ _ _ _ _ _ _ a b hdef X _ hss
  classical
  obtain ⟨Λ, hΛ⟩ := exists_isMaximalOrder a b hdef.neg_left.ne hdef.neg_right.ne
  obtain ⟨X₀, hX₀, hss₀, θ, hθ, hθΛ⟩ := hD (κ := κ) p a b hdef Λ hΛ
  have : Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
    @Fintype.ofFinite _ (RH.CdData.finite_classSet_of_isOrder hdef.neg_left hdef.neg_right Λ hΛ.isOrder)
  have : Fintype ↥(ModularCurve.ssPlaces p 1 κ) := (hfin p 1 κ).fintype
  obtain ⟨Φ₁, hΦ, -⟩ := hCD (κ := κ) p X₀ hss₀ a b hdef Λ hΛ θ hθ hθΛ
  have hj : X.j ∈ ModularCurve.ssJSet p κ := mem_ssJSet_of_supersingular p X hss
  obtain ⟨V, hV, -, hVj⟩ := RH.CdData.exists_ssPlace_of_moduliPlace_one p X hj ⊥ (by simp)
  obtain ⟨x, hx⟩ := ClassSet.mk_surjective (Φ₁.symm ⟨V, hV⟩)
  have hjx : X.j = ((Φ₁ (ClassSet.mk _ x)).1).evalAt (ModularCurve.jGeomGen κ 1) := by
    rw [hx, Equiv.apply_symm_apply]
    exact hVj.symm
  obtain ⟨-, θW, hθW, hθWr⟩ := hΦ x X hjx
  exact ⟨Submodule.conjByFiniteIdele Λ x, θW, hΛ.conjByFiniteIdele x, hθW, hθWr⟩

/-- **Ogg in the rings from Ogg on the curves, without the node `DeuringEnd`.** On the proof path: the shtuka's flip
read in the rings needs only `OggCurves`, `DeuringFrobenius` and the Fermat tree's statements. -/
theorem oggRings_of_flt (hC : OggCurves) (hF : DeuringFrobenius) (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0}) : OggRings :=
  oggRings_of_deuring hC hF hD (deuringEnd_of_flt hD hCD hfin)

/-- **Deuring both ways.** Every definite `ℍ[ℚ, a, b]` ramified exactly at `p` has a maximal order; with the Fermat
tree's statements, every maximal order is the endomorphism ring of a supersingular curve (`DeuringEvery`) and every
supersingular curve's endomorphism ring is a maximal order (`DeuringEnd`). -/
theorem deuring_both_ways (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0}) :
    (∀ (p : ℕ) (a b : ℚ), IsDefiniteRamifiedExactlyAt a b p → ∃ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ) ∧
      DeuringEvery ∧ DeuringEnd :=
  ⟨fun _ a b hdef => exists_isMaximalOrder a b hdef.neg_left.ne hdef.neg_right.ne, hD,
    deuringEnd_of_flt hD hCD hfin⟩

end RH.OggShtuka
