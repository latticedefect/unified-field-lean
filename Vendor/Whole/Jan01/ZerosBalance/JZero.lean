import Vendor.Whole.Jan01.ZerosBalance.Deuring
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsMaximalOrder_exists_ofFiniteIdele_eq_of_forall_mul_mem
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_eq_ofFiniteIdele_iff
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_one
import Vendor.FLT.Theorems.Thm_Submodule_ofFiniteIdele_diagonal_mul
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsMaximalOrder_conjByFiniteIdele

/-!
# `End(E) ≅ O_L(I)` for the curve `j = 0` in characteristic `11`

Tom, 2027-01-01: "Do j = 0".

`Deuring.lean` proved `End(E) ≅ O` for every curve with `j = 1728` in characteristic `11`. Here the other curve: **every elliptic
curve with `j = 0` has its endomorphism ring isomorphic to the left order of `I`**, `O_L(I) = {z : z I ⊆ I}`, `I` the ideal of the
second class of the lattice network (`end_eq_leftOrder`).

**The argument.**
* `I` is a right `O`-ideal in `O` containing `2 O` (`I_rideal`, `I_le_O`, `two_O`), so FLT gives a finite idele `x` with
  `I = B ∩ x Ô` (`exists_ofFiniteIdele_eq_of_forall_mul_mem`).
* **The left order.** `leftOrder` is an order (`leftOrder_isOrder`: `2 O ⊆ O_L(I) ⊆ ½ O`). The order of the class of `x`,
  `B ∩ x Ô x⁻¹`, lies in it (`conj_le_leftOrder`: `(x b x⁻¹)(x b') = x (b b')`, the box of `O` closed under products, `box_mul`),
  and it is maximal (FLT), so the two are equal (`conj_eq_leftOrder`).
* **The place.** The class of `x` is not the class of `1`: otherwise `I = δ O` for a unit `δ` (FLT's
  `ofFiniteIdele_diagonal_mul`, `ofFiniteIdele_eq_ofFiniteIdele_iff`), against `two_classes` (`mk_ne_one`). The class of `1` goes to
  the place `j = 1728` (`place_one`, the Brandt diagonal `4/4 = 1` of `Deuring.lean`), so the class of `x` goes to the other, `j = 0`.
* FLT's Čerednik–Drinfeld matching then gives `End(W) ≅ B ∩ x Ô x⁻¹ = O_L(I)` at every `W` with `j = 0`.

**Triviality check.** The content is FLT's theorems; new is that the tree's lattice `I` is the class of the curve `j = 0` and its
left order is that curve's endomorphism ring.

**Not here.** An explicit `ℤ`-basis of `O_L(I)` and its six units.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

noncomputable section

namespace RH.ZerosBalance.Deuring

open RH.ZerosBalance.Eleven RH.CdBalance RH.Thesis.Ricci.CMOrders QuaternionAlgebra ModularCurve CerednikDrinfeld
open scoped Quaternion TensorProduct Pointwise

/-- The ideal `I` of the second class. -/
abbrev Iset : Submodule ℤ B := Submodule.span ℤ (Set.range vI)

/-- **The left order of `I`**: `{z : z I ⊆ I}`. -/
def leftOrder : Submodule ℤ B where
  carrier := {z | ∀ y ∈ Iset, z * y ∈ Iset}
  add_mem' := fun ha hb y hy => by rw [add_mul]; exact add_mem (ha y hy) (hb y hy)
  zero_mem' := fun y _ => by rw [zero_mul]; exact Submodule.zero_mem _
  smul_mem' := fun c z hz y hy => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (hz y hy)

theorem mem_leftOrder (z : B) : z ∈ leftOrder ↔ ∀ y ∈ Iset, z * y ∈ Iset := Iff.rfl

/-! ## 1. `I` as a right ideal of `O` -/

theorem I_le_O : Iset ≤ Lam1 2 := by
  rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact (mem_O_iff _).2 (I_sub_O m)

theorem I_rideal : ∀ z ∈ Iset, ∀ μ ∈ Lam1 2, z * μ ∈ Iset := by
  intro z hz μ hμ
  rw [mem_O_iff] at hμ
  induction hμ using Submodule.span_induction with
  | mem μ hμ =>
    obtain ⟨n, rfl⟩ := hμ
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨m, rfl⟩ := hz; exact I_ideal m n
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add μ ν _ _ hμ hν => rw [mul_add]; exact add_mem hμ hν
  | smul c μ _ hμ => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hμ

/-- The coefficients of `2 O` in `I`. -/
def twoOCert : Fin 4 → Fin 4 → ℤ := ![![4, 0, -1, -2], ![0, 4, -2, -3], ![2, 0, 0, -1], ![0, 2, -1, -1]]

theorem two_vO (m : Fin 4) : (2 : ℤ) • vO m ∈ Iset := by
  refine mem_of_cert (twoOCert m) ?_
  fin_cases m <;> ext <;> simp [Fin.sum_univ_four, vI, vO, vLam1, f0, f1, f2, f3, twoOCert] <;> norm_num

/-- **`2 O ⊆ I`.** -/
theorem two_O : ∀ μ ∈ Lam1 2, (2 : ℤ) • μ ∈ Iset := by
  intro μ hμ
  rw [mem_O_iff] at hμ
  induction hμ using Submodule.span_induction with
  | mem μ hμ => obtain ⟨m, rfl⟩ := hμ; exact two_vO m
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add μ ν _ _ hμ hν => rw [smul_add]; exact add_mem hμ hν
  | smul c μ _ hμ => rw [smul_comm]; exact Submodule.smul_mem _ c hμ

/-! ## 2. The left order is an order -/

theorem two_mem_leftOrder {μ : B} (hμ : μ ∈ Lam1 2) : (2 : ℤ) • μ ∈ leftOrder := fun y hy => by
  rw [smul_mul_assoc]; exact two_O _ (isOrder.mul_mem hμ (I_le_O hy))

theorem leftOrder_le : leftOrder ≤ Submodule.span ℤ (Set.range fun m => ((1 : ℚ) / 2) • vO m) := by
  intro z hz
  have h2 : (2 : B) ∈ Iset := by
    have := two_vO 0; rwa [show vO 0 = 1 from vO_zero, two_zsmul, ← two_mul, mul_one] at this
  have hz2 : z * 2 ∈ Lam1 2 := I_le_O (hz 2 h2)
  rw [mem_O_iff] at hz2
  obtain ⟨c, hc⟩ := coords_of_mem hz2
  refine mem_of_certN c ?_
  have e : z * (2 : B) = (2 : ℚ) • z := by rw [mul_two, two_smul]
  have hz' : z = ((1 : ℚ) / 2) • (z * 2) := by rw [e, smul_smul]; norm_num
  rw [hz', hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_comm]

theorem leftOrder_isOrder : IsOrder leftOrder where
  one_mem := fun y hy => by rw [one_mul]; exact hy
  mul_mem := fun z w hz hw y hy => by rw [mul_assoc]; exact hz _ (hw y hy)
  spanTop := by
    rw [eq_top_iff, ← isOrder.spanTop, Submodule.span_le]
    intro v hv
    have h := Submodule.subset_span (R := ℚ) (two_mem_leftOrder hv)
    have : v = (1 / 2 : ℚ) • ((2 : ℤ) • v) := by rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; norm_num
    rw [this]
    exact Submodule.smul_mem _ _ h
  fg := Submodule.FG.of_le (Submodule.fg_span (Set.finite_range _)) leftOrder_le

/-! ## 3. `I = B ∩ x Ô`, and `B ∩ x Ô x⁻¹` is the left order -/

theorem exists_idele : ∃ x : (B ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ)ˣ,
    Submodule.ofFiniteIdele (Lam1 2) x = Iset :=
  IsMaximalOrder.exists_ofFiniteIdele_eq_of_forall_mul_mem 11 hdef11 maximal Iset I_le_O I_rideal
    ⟨2, two_ne_zero, two_O⟩

/-- **The box of `O` is closed under products.** -/
theorem box_mul {u v : B ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ}
    (hu : u ∈ Submodule.finiteAdeleBox (Lam1 2)) (hv : v ∈ Submodule.finiteAdeleBox (Lam1 2)) :
    u * v ∈ Submodule.finiteAdeleBox (Lam1 2) := by
  induction hu using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨z, hz, a, ha, rfl⟩ := hu
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨z', hz', a', ha', rfl⟩ := hv
      refine AddSubgroup.subset_closure ⟨z * z', isOrder.mul_mem hz hz', a * a', fun w => ?_, ?_⟩
      · exact mul_mem (ha w) (ha' w)
      · rw [Algebra.TensorProduct.tmul_mul_tmul]
    | zero => rw [mul_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [mul_add]; exact add_mem hv hw
    | neg v _ hv => convert neg_mem hv using 1; first | exact mul_neg (z ⊗ₜ[ℚ] a) v | simp
  | zero => rw [zero_mul]; exact zero_mem _
  | add u w _ _ hu hw => rw [add_mul]; exact add_mem hu hw
  | neg u _ hu => convert neg_mem hu using 1; first | exact neg_mul u v | simp

/-- **`B ∩ x Ô x⁻¹` lies in the left order of `B ∩ x Ô`.** -/
theorem conj_le_leftOrder (x : (B ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ)ˣ)
    (hx : Submodule.ofFiniteIdele (Lam1 2) x = Iset) : Submodule.conjByFiniteIdele (Lam1 2) x ≤ leftOrder := by
  intro z hz y hy
  rw [← hx] at hy ⊢
  rw [Submodule.mem_conjByFiniteIdele_iff] at hz
  rw [Submodule.mem_ofFiniteIdele_iff] at hy ⊢
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨b', hb', hby⟩ := hy
  refine ⟨b * b', box_mul hb hb', ?_⟩
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulRight, AddMonoidHom.coe_mulLeft] at hbz hby ⊢
  rw [show (z * y) ⊗ₜ[ℚ] (1 : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ) =
      (z ⊗ₜ[ℚ] (1 : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ)) *
        (y ⊗ₜ[ℚ] (1 : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ)) by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], ← hbz, ← hby]
  simp [mul_assoc]

/-- **`B ∩ x Ô x⁻¹ = O_L(I)`**: the left order contains the maximal order of the class. -/
theorem conj_eq_leftOrder (x : (B ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ)ˣ)
    (hx : Submodule.ofFiniteIdele (Lam1 2) x = Iset) : Submodule.conjByFiniteIdele (Lam1 2) x = leftOrder :=
  ((IsMaximalOrder.conjByFiniteIdele maximal x).2 leftOrder leftOrder_isOrder (conj_le_leftOrder x hx)).symm

/-! ## 4. The class of `I` is not the class of `1` -/

theorem mk_ne_one (x : (B ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers ℚ) ℚ)ˣ)
    (hx : Submodule.ofFiniteIdele (Lam1 2) x = Iset) : ClassSet.mk U x ≠ ClassSet.mk U 1 := by
  intro h
  obtain ⟨hδ, hh, k, hk, rfl⟩ := (DoubleCoset.eq _ _ _ _).mp h.symm
  obtain ⟨δ, rfl⟩ := MonoidHom.mem_range.mp hh
  rw [mul_one, Submodule.ofFiniteIdele_diagonal_mul] at hx
  have hk1 := (Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff (Lam1 2) isOrder.fg isOrder.spanTop k 1).2 (by
      rw [mul_one]; exact inv_mem hk)
  rw [Submodule.ofFiniteIdele_one (Lam1 2) isOrder.fg isOrder.spanTop] at hk1
  rw [hk1] at hx
  apply two_classes
  refine ⟨(δ : B), ?_⟩
  have hs : Submodule.span ℤ (Set.range fun m => (δ : B) * vO m) = δ • Lam1 2 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨vO m, (mem_O_iff _).2 (Submodule.subset_span ⟨m, rfl⟩), rfl⟩
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
      exact mul_mem_span (δ : B) ((mem_O_iff w).1 hw)
  rw [hs]
  exact hx

/-! ## 5. `End(E_0) ≅ O_L(I)` -/

open RH.ZerosBalance.Curves in
/-- **Every elliptic curve with `j = 0` in characteristic `11` has endomorphism ring the left order of `I`**, over the residue
field of a place of `ℚ̄` over `11`: an injective ring map from its endomorphisms to `ℍ(−1, −11)` with image exactly
`O_L(I) = {z : z I ⊆ I}`, `I` the ideal of the second class of the lattice network. -/
theorem end_eq_leftOrder (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 11)
    [DecidableEq (IsLocalRing.ResidueField A)] [IsAlgClosed (IsLocalRing.ResidueField A)]
    [CharP (IsLocalRing.ResidueField A) 11] [Algebra (ZMod 11) (IsLocalRing.ResidueField A)]
    [Algebra.IsAlgebraic (ZMod 11) (IsLocalRing.ResidueField A)]
    (W : WeierstrassCurve (IsLocalRing.ResidueField A)) [W.IsElliptic] (hW : W.j = 0) :
    ∃ θW : ↥(WeierstrassCurve.rationalEndSubring (IsLocalRing.ResidueField A) W) →+* B,
      Function.Injective θW ∧ Set.range θW = (leftOrder : Set B) := by
  obtain ⟨hα, hβ⟩ := RH.HeckeMatchLevelOne.heckeAlphaC_heckeBetaC_isIntegral (IsLocalRing.ResidueField A) 1 2
  obtain ⟨X₀, hX₀, hss, θ, hθ, hθΛ⟩ :=
    WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
      (κ := IsLocalRing.ResidueField A) 11 (-1) (-(4 * ((2 : ℤ) : ℚ) + 3)) hdef11 (Lam1 2) maximal
  letI : Fintype (ClassSet U) :=
    @Fintype.ofFinite _ (RH.CdData.finite_classSet_of_isOrder (by norm_num) (by norm_num) (Lam1 2) isOrder)
  letI : Fintype ↥(ssPlaces 11 1 (IsLocalRing.ResidueField A)) :=
    (ModularCurve.ssPlaces_finite 11 1 (IsLocalRing.ResidueField A)).fintype
  obtain ⟨Φ, hcurve, hΦ⟩ := CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
    11 X₀ hss (-1) (-(4 * ((2 : ℤ) : ℚ) + 3)) hdef11 (Lam1 2) maximal θ hθ hθΛ
  have hd : ssHeckeMatrixC 11 (IsLocalRing.ResidueField A) 1 2 hα hβ (Φ (ClassSet.mk U 1)) (Φ (ClassSet.mk U 1)) = 1 := by
    rw [hΦ 2 Nat.prime_two (by norm_num) hα hβ, diag_one]
  have key : ∀ s : Fin 2, B11 s s = 1 → s = 0 := by decide
  have h1 : (placeEquiv (K := IsLocalRing.ResidueField A)).symm (Φ (ClassSet.mk U 1)) = 0 := by
    have e := hecke_entry A hA hα hβ ((placeEquiv (K := IsLocalRing.ResidueField A)).symm (Φ (ClassSet.mk U 1)))
      ((placeEquiv (K := IsLocalRing.ResidueField A)).symm (Φ (ClassSet.mk U 1)))
    rw [Equiv.apply_symm_apply, hd] at e
    exact key _ e.symm
  obtain ⟨x, hx⟩ := exists_idele
  have hne : (placeEquiv (K := IsLocalRing.ResidueField A)).symm (Φ (ClassSet.mk U x)) ≠ 0 := by
    intro h0
    apply mk_ne_one x hx
    apply Φ.injective
    apply (placeEquiv (K := IsLocalRing.ResidueField A)).symm.injective
    rw [h0, h1]
  have hx1 : (placeEquiv (K := IsLocalRing.ResidueField A)).symm (Φ (ClassSet.mk U x)) = 1 := by
    have : ∀ s : Fin 2, s ≠ 0 → s = 1 := by decide
    exact this _ hne
  have hj : ((Φ (ClassSet.mk U x)).1).evalAt (jGeomGen (IsLocalRing.ResidueField A) 1) = 0 := by
    rw [← Equiv.apply_symm_apply (placeEquiv (K := IsLocalRing.ResidueField A)) (Φ (ClassSet.mk U x)), hx1, placeEquiv_j]
    rfl
  obtain ⟨-, θW, hθW, hrange⟩ := hcurve x W (by rw [hW, hj])
  exact ⟨θW, hθW, by rw [hrange, conj_eq_leftOrder x hx]⟩

end RH.ZerosBalance.Deuring
