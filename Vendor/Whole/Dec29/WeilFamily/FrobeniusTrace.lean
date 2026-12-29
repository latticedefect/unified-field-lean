import Vendor.Whole.Dec29.WeilFamily.FibreGenusOne

/-!
# Frobenius traces of `τ`'s monodromy: the action of `F_y` on `R¹toU_*(ℤ/ℓⁿ⁺¹)` is the stalk Frobenius at `ȳ`

Tom, 2026-12-29: "build the universal curve for tau too".

`FibreGenusOne.lean` built the `ℓ`-adic monodromy `σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` of the universal curve `E → U`, with
`ℤ_ℓ` entries reducing mod `ℓⁿ⁺¹` to the action of `π₁(U, x̄)` on `Mₙ = R¹toU_*(ℤ/ℓⁿ⁺¹)` read at `x̄` (Tag 0DV5 (3)).
`Monodromy.lean` names the Frobenius traces, `MonodromyFrobeniusTrace p ℓ x σ`. Here:

* **The `ℓ`-adic passage of traces and determinants.** `trace_eq_of_levels`, `det_eq_of_levels`: if the trace
  (determinant) of the level matrices of `g` is `a mod ℓⁿ⁺¹` for every `n`, the trace (determinant) of `σ(g)` is `a`
  (`PadicInt.ext_of_toZModPow`).
* **The level trace is basis free.** `trace_levelRep`: the trace of `levelRep M b g` is the trace of `ρ(g)` on `M`.
* **The Frobenius acts on `Mₙ` as on the stalk at `ȳ` (step (a)).** For a closed point `y` of `U_{𝔽_p}`, `ȳ` the
  geometric point `Spec κ(y)^alg → U` and `F_y = geometricFrobeniusFamily (UToSpec (ZMod p)) x y`:
  `frobStalkIso` (`psi` of `R1Rank.lean`, then the port's `finiteLocallyConstantAbelianStalkIso` at the path from `ȳ`
  to `x̄` that `geometricFrobeniusFamily` chose) is an additive isomorphism `Mₙ ≃ (R¹toU_*(ℤ/ℓⁿ⁺¹))_ȳ`, and
  **`frobStalkIso_frobenius`**: it carries `ρ(F_y)` to the map of stalks of the geometric Frobenius
  `frobeniusPointHom U y : ȳ → ȳ` (Tag 04FN). The port's
  `geometricPointStalkMap_finiteLocallyConstantAbelianStalkIso` and `inv_localElement_hom` do the work: the inverse of
  the arithmetic Frobenius element acts on fibres by precomposition with `Spec` of the geometric Frobenius of
  `κ(y)^alg`. **`trace_frobenius_level_eq_stalkTrace`**: the level trace of `F_y` is the `ℤ/ℓⁿ⁺¹`-trace of the stalk
  Frobenius.
* **The fibre statement (named).** `StalkFrobeniusTraceR1 p ℓ h2 hℓ`: at every closed point `y` and level `n`, the
  `ℤ/ℓⁿ⁺¹`-trace of the geometric Frobenius on the stalk of `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `ȳ` is `a_{E_y}`. It mentions no base
  point and no `σ`: it is a statement about one fibre, `E_y`. `StalkFrobeniusDetR1`: the determinant is `#κ(y)`.
* **`monodromyFrobeniusTrace_of_stalk`**: `StalkFrobeniusTraceR1` gives `MonodromyFrobeniusTrace p ℓ x σ` for every `σ`
  lifting the levels (`exists_monodromy_rep_univ`), `p ≥ 5`, `ℓ ≠ p`; `det_monodromy_frobenius_of_stalk`: the
  determinant `#κ(y)`.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
  Stacks.GroupCohomology Stacks.Frobenius

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-! ## The `ℓ`-adic passage of traces and determinants -/

section Passage

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] {r : ℕ}

/-- The matrix of `ℤ_ℓ` entries of `σ(g)`, given that its entries have norm `≤ 1`. -/
def intMatrix (A : Matrix (Fin r) (Fin r) ℚ_[ℓ]) (h : ∀ i j, ‖A i j‖ ≤ 1) : Matrix (Fin r) (Fin r) ℤ_[ℓ] :=
  fun i j => ⟨A i j, h i j⟩

theorem intMatrix_map (A : Matrix (Fin r) (Fin r) ℚ_[ℓ]) (h : ∀ i j, ‖A i j‖ ≤ 1) :
    (intMatrix A h).map (PadicInt.Coe.ringHom (p := ℓ)) = A := by
  ext i j
  rfl

/-- **The trace passes to the `ℓ`-adic limit**: if `σ(g)` has `ℤ_ℓ` entries reducing mod `ℓⁿ⁺¹` to the entries of the
level matrices `levₙ(g)`, and the trace of every `levₙ(g)` is `a mod ℓⁿ⁺¹`, then the trace of `σ(g)` is `a`. -/
theorem trace_eq_of_levels (A : Matrix (Fin r) (Fin r) ℚ_[ℓ])
    (lev : ∀ n : ℕ, Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1))))
    (hA : ∀ i j, ∃ h : ‖A i j‖ ≤ 1, ∀ n, PadicInt.toZModPow (n + 1) (⟨A i j, h⟩ : ℤ_[ℓ]) = lev n i j)
    (a : ℤ) (ha : ∀ n, (lev n).trace = (a : ZMod (ℓ ^ (n + 1)))) : A.trace = a := by
  have h : ∀ i j, ‖A i j‖ ≤ 1 := fun i j => (hA i j).1
  have hred : ∀ n i j, PadicInt.toZModPow (n + 1) (intMatrix A h i j) = lev n i j := fun n i j =>
    (hA i j).2 n
  have hT : (intMatrix A h).trace = (a : ℤ_[ℓ]) := by
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    cases n with
    | zero =>
      haveI : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ n =>
      rw [Matrix.trace, map_sum, map_intCast]
      simp only [Matrix.diag, hred]
      exact ha n
  rw [← intMatrix_map A h, ← AddMonoidHom.map_trace, hT, map_intCast]

/-- **The determinant passes to the `ℓ`-adic limit.** -/
theorem det_eq_of_levels (A : Matrix (Fin r) (Fin r) ℚ_[ℓ])
    (lev : ∀ n : ℕ, Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1))))
    (hA : ∀ i j, ∃ h : ‖A i j‖ ≤ 1, ∀ n, PadicInt.toZModPow (n + 1) (⟨A i j, h⟩ : ℤ_[ℓ]) = lev n i j)
    (a : ℤ) (ha : ∀ n, (lev n).det = (a : ZMod (ℓ ^ (n + 1)))) : A.det = a := by
  have h : ∀ i j, ‖A i j‖ ≤ 1 := fun i j => (hA i j).1
  have hred : ∀ n, (intMatrix A h).map (PadicInt.toZModPow (n + 1)) = lev n := fun n => by
    ext i j
    exact (hA i j).2 n
  have hT : (intMatrix A h).det = (a : ℤ_[ℓ]) := by
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    cases n with
    | zero =>
      haveI : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ n =>
      rw [RingHom.map_det, map_intCast, RingHom.mapMatrix_apply, hred]
      exact ha n
  rw [← intMatrix_map A h, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hT, map_intCast]

end Passage

/-! ## The level trace is the trace of the action -/

section LevelTrace

variable {Λ : Type} [CommRing Λ] {G : Type (u + 1)} [Group G] [TopologicalSpace G]

/-- **The trace of the level matrix is the trace of the action**, in any basis. -/
theorem trace_levelRep (M : Stacks.GroupCohomology.FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ G) {r : ℕ}
    (b : Module.Basis (Fin r) Λ M.obj.obj.obj.V) (g : G) :
    ((levelRep M b g : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ).trace =
      LinearMap.trace Λ M.obj.obj.obj.V (M.obj.obj.obj.ρ g).hom := by
  rw [levelRep_apply, LinearMap.trace_eq_matrix_trace Λ b]

/-- **The determinant of the level matrix is the determinant of the action.** -/
theorem det_levelRep (M : Stacks.GroupCohomology.FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ G) {r : ℕ}
    (b : Module.Basis (Fin r) Λ M.obj.obj.obj.V) (g : G) :
    ((levelRep M b g : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ).det =
      LinearMap.det (M.obj.obj.obj.ρ g).hom := by
  rw [levelRep_apply, LinearMap.det_toMatrix]

end LevelTrace

/-! ## Traces of additive endomorphisms of `ℓⁿ⁺¹`-torsion groups -/

section ZModTrace

open Classical in
/-- **The `ℤ/N`-trace of an additive endomorphism** of an abelian group killed by `N` (and `0` if the group is not
killed by `N`): additive maps of `ℤ/N`-modules are `ℤ/N`-linear. -/
def zmodTrace (N : ℕ) [NeZero N] {S : Type*} [AddCommGroup S] (f : S →+ S) : ZMod N :=
  if h : ∀ s : S, N • s = 0 then
    letI := AddCommGroup.zmodModule h
    LinearMap.trace (ZMod N) S (f.toZModLinearMap N)
  else 0

open Classical in
/-- **The `ℤ/N`-determinant of an additive endomorphism** of an abelian group killed by `N`. -/
def zmodDet (N : ℕ) [NeZero N] {S : Type*} [AddCommGroup S] (f : S →+ S) : ZMod N :=
  if h : ∀ s : S, N • s = 0 then
    letI := AddCommGroup.zmodModule h
    LinearMap.det (f.toZModLinearMap N)
  else 0

variable {N : ℕ} [NeZero N] {A S : Type*} [AddCommGroup A] [Module (ZMod N) A] [Module.Free (ZMod N) A]
  [Module.Finite (ZMod N) A] [AddCommGroup S]

/-- The linear equivalence underlying an additive equivalence of `ℤ/N`-modules. -/
def zmodLinearEquiv [Module (ZMod N) S] (e : A ≃+ S) : A ≃ₗ[ZMod N] S :=
  { e with map_smul' := ZMod.map_smul e.toAddMonoidHom }

/-- **Conjugate endomorphisms have the same `ℤ/N`-trace**: if an additive equivalence `e : A ≃ S` carries `f` to `g`,
the `ℤ/N`-trace of `g` is the trace of `f`. -/
theorem zmodTrace_eq_of_addEquiv (e : A ≃+ S) (f : A →ₗ[ZMod N] A) (g : S →+ S)
    (h : ∀ v, e (f v) = g (e v)) : zmodTrace N g = LinearMap.trace (ZMod N) A f := by
  have hS : ∀ s : S, N • s = 0 := fun s => by
    obtain ⟨v, rfl⟩ := e.surjective s
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_self, zero_smul, map_zero]
  rw [zmodTrace, dif_pos hS]
  letI := AddCommGroup.zmodModule hS
  rw [← LinearMap.trace_conj' f (zmodLinearEquiv e)]
  congr 1
  ext s
  obtain ⟨v, rfl⟩ := e.surjective s
  show g (e v) = e (f ((zmodLinearEquiv e).symm (e v)))
  rw [← h]
  congr 2
  exact ((zmodLinearEquiv e).symm_apply_apply v).symm

/-- **Conjugate endomorphisms have the same `ℤ/N`-determinant.** -/
theorem zmodDet_eq_of_addEquiv (e : A ≃+ S) (f : A →ₗ[ZMod N] A) (g : S →+ S)
    (h : ∀ v, e (f v) = g (e v)) : zmodDet N g = LinearMap.det f := by
  have hS : ∀ s : S, N • s = 0 := fun s => by
    obtain ⟨v, rfl⟩ := e.surjective s
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_self, zero_smul, map_zero]
  rw [zmodDet, dif_pos hS]
  letI := AddCommGroup.zmodModule hS
  rw [← LinearMap.det_conj f (zmodLinearEquiv e)]
  congr 1
  ext s
  obtain ⟨v, rfl⟩ := e.surjective s
  show g (e v) = e (f ((zmodLinearEquiv e).symm (e v)))
  rw [← h]
  congr 2
  exact ((zmodLinearEquiv e).symm_apply_apply v).symm

end ZModTrace

/-! ## The Frobenius at a closed point acts on `Mₙ` as the stalk Frobenius at `ȳ` -/

section Frobenius

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime] (h2 : (2 : ZMod p) ≠ 0) (hℓ : (ℓ : ZMod p) ≠ 0)

attribute [local instance] neZero_pow_succ

/-- The residue field at a closed point of `U_{𝔽_p}` is finite. -/
theorem finite_residueField_U (y : closedPoints (UBase (ZMod p))) :
    Finite ((UBase (ZMod p)).residueField y.1) :=
  finite_residueField (UToSpec (ZMod p)) y.1 y.2

/-- The path from `ȳ` to `x̄` chosen by `geometricFrobeniusFamily`. -/
def frobPath (x : GeometricPoint (UBase (ZMod p))) (y : closedPoints (UBase (ZMod p))) :
    finiteEtaleFiberFunctor (geometricPointAt (UBase (ZMod p)) y.1) ≅ finiteEtaleFiberFunctor x :=
  (nonempty_finiteEtaleFiberFunctorIso (UBase (ZMod p)) (geometricPointAt (UBase (ZMod p)) y.1) x).some

/-- The stalk at `ȳ = geometricPointAt U y` of `R¹toU_*(ℤ/ℓⁿ⁺¹)`, on the bounded small étale site of `U`. -/
abbrev r1Stalk (y : closedPoints (UBase (ZMod p))) (n : ℕ) : AddCommGrpCat.{1} :=
  (abelianEtaleStalkFunctor.{0, 1} (siteU (ZMod p)) (UObj (ZMod p)).1 (UObj (ZMod p)).2
    (geometricPointAt (UBase (ZMod p)) y.1)).obj (monoAb (ZMod p) h2 ℓ hℓ n).obj

/-- **The geometric Frobenius on the stalk of `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `ȳ`**: the map of stalks (Tag 04FN) of the
endomorphism `frobeniusPointHom U y` of `ȳ`, `Spec` of the geometric Frobenius of `κ(y)^alg`. -/
def r1StalkFrob (y : closedPoints (UBase (ZMod p))) (n : ℕ) : r1Stalk p ℓ h2 hℓ y n →+ r1Stalk p ℓ h2 hℓ y n :=
  have := finite_residueField_U p y
  ((geometricPointStalkMap (siteU (ZMod p)) (UObj (ZMod p)).1 (UObj (ZMod p)).2
    (frobeniusPointHom (UBase (ZMod p)) y.1) AddCommGrpCat.{1}).app
      (monoAb (ZMod p) h2 ℓ hℓ n).obj.obj).hom

/-- **`Mₙ` is the stalk at `ȳ`**: the group underlying the monodromy module at `x̄` (`psi`, `R1Rank.lean`) and the
port's stalk identification `finiteLocallyConstantAbelianStalkIso` along the path `frobPath x y`. -/
def frobStalkIso (x : GeometricPoint (UBase (ZMod p))) (y : closedPoints (UBase (ZMod p))) (n : ℕ) :
    (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x).obj.obj.obj.V ≃+ r1Stalk p ℓ h2 hℓ y n :=
  ((finiteContinuousAbelianForget (EtaleFundamentalGroup (UBase (ZMod p)) x)).mapIso
      (psi (ZMod p) h2 ℓ hℓ x n) ≪≫
    ((finiteLocallyConstantAbelianStalkIso (siteU (ZMod p)) (UObj (ZMod p)) (frobPath p x y)).app
      (monoAb (ZMod p) h2 ℓ hℓ n)).symm).addCommGroupIsoToAddEquiv

/-- **The geometric Frobenius element `F_y` acts on `Mₙ` as the stalk Frobenius at `ȳ`** (step (a) of the Frobenius
traces). -/
theorem frobStalkIso_frobenius (x : GeometricPoint (UBase (ZMod p))) (y : closedPoints (UBase (ZMod p))) (n : ℕ)
    (v : (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x).obj.obj.obj.V) :
    frobStalkIso p ℓ h2 hℓ x y n
        (((monodromyModule (ZMod p) h2 ℓ hℓ n 1 x).obj.obj.obj.ρ
          (geometricFrobeniusFamily (UToSpec (ZMod p)) x y)).hom v) =
      r1StalkFrob p ℓ h2 hℓ y n (frobStalkIso p ℓ h2 hℓ x y n v) := by
  have := finite_residueField_U p y
  -- `ρ(F_y)` on `Mₙ` is carried by `psi` to `ρ(F_y)` on the 0DV5 module of `monoAb n`
  have hpsi := ConcreteCategory.congr_hom
    ((psi (ZMod p) h2 ℓ hℓ x n).hom.hom.hom.hom.comm (geometricFrobeniusFamily (UToSpec (ZMod p)) x y)) v
  -- the port: the stalk map of `frobeniusPointHom` is the action of the transported `localElement⁻¹`
  have hst := geometricPointStalkMap_finiteLocallyConstantAbelianStalkIso (siteU (ZMod p)) (UObj (ZMod p))
    (frobPath p x y) (frobeniusPointHom (UBase (ZMod p)) y.1)
    ((frobeniusDataOfPath x y (frobPath p x y)).localElement⁻¹)
    (inv_localElement_hom x y (frobPath p x y)) (monoAb (ZMod p) h2 ℓ hℓ n)
  have hF : (etaleFundamentalGroupMulEquiv (frobPath p x y))
      (frobeniusDataOfPath x y (frobPath p x y)).localElement⁻¹ =
        geometricFrobeniusFamily (UToSpec (ZMod p)) x y :=
    map_inv _ _
  rw [hF] at hst
  set I := (finiteLocallyConstantAbelianStalkIso (siteU (ZMod p)) (UObj (ZMod p)) (frobPath p x y)).app
    (monoAb (ZMod p) h2 ℓ hℓ n) with hI
  set R := ((canonicalFiniteLocallyConstantAbelianSheafEquivalence (siteU (ZMod p)) (UObj (ZMod p)) x).functor.obj
    (monoAb (ZMod p) h2 ℓ hℓ n)).obj.obj.obj.ρ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) with hR
  set Sm := (geometricPointStalkMap (siteU (ZMod p)) (UObj (ZMod p)).1 (UObj (ZMod p)).2
    (frobeniusPointHom (UBase (ZMod p)) y.1) AddCommGrpCat.{1}).app (monoAb (ZMod p) h2 ℓ hℓ n).obj.obj with hSm
  have hst' : Sm ≫ I.hom = I.hom ≫ R := hst
  have hii : ∀ w, I.hom.hom (I.inv.hom w) = w := fun w => ConcreteCategory.congr_hom I.inv_hom_id w
  have key : ∀ w, Sm.hom (I.inv.hom w) = I.inv.hom (R.hom w) := by
    intro w
    have h1 := congrArg (fun f => f.hom (I.inv.hom w)) hst'
    change I.hom.hom (Sm.hom (I.inv.hom w)) = R.hom (I.hom.hom (I.inv.hom w)) at h1
    rw [hii] at h1
    have h3 := congrArg I.inv.hom h1
    exact (ConcreteCategory.congr_hom I.hom_inv_id _).symm.trans h3
  have hpsi' : (psi (ZMod p) h2 ℓ hℓ x n).hom.hom.hom.hom.hom.hom
      (((monodromyModule (ZMod p) h2 ℓ hℓ n 1 x).obj.obj.obj.ρ
        (geometricFrobeniusFamily (UToSpec (ZMod p)) x y)).hom v) =
      R.hom ((psi (ZMod p) h2 ℓ hℓ x n).hom.hom.hom.hom.hom.hom v) := hpsi
  change I.inv.hom ((psi (ZMod p) h2 ℓ hℓ x n).hom.hom.hom.hom.hom.hom
      (((monodromyModule (ZMod p) h2 ℓ hℓ n 1 x).obj.obj.obj.ρ
        (geometricFrobeniusFamily (UToSpec (ZMod p)) x y)).hom v)) =
    Sm.hom (I.inv.hom ((psi (ZMod p) h2 ℓ hℓ x n).hom.hom.hom.hom.hom.hom v))
  rw [hpsi']
  exact (key _).symm

/-- **The level trace of `F_y` is the `ℤ/ℓⁿ⁺¹`-trace of the stalk Frobenius at `ȳ`**, in the basis of any
trivialization of the tower. -/
theorem trace_frobenius_level_eq_stalkTrace (x : GeometricPoint (UBase (ZMod p)))
    (τ : LevelTrivialization ℓ (fun n => monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) 2)
    (y : closedPoints (UBase (ZMod p))) (n : ℕ) :
    ((levelRep (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) (τ.basis n)
        (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : GL (Fin 2) (ZMod (ℓ ^ (n + 1)))) :
        Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))).trace =
      zmodTrace (ℓ ^ (n + 1)) (r1StalkFrob p ℓ h2 hℓ y n) := by
  have := Module.Free.of_basis (τ.basis n)
  have := Module.Finite.of_basis (τ.basis n)
  rw [trace_levelRep]
  exact (zmodTrace_eq_of_addEquiv (frobStalkIso p ℓ h2 hℓ x y n) _ (r1StalkFrob p ℓ h2 hℓ y n)
    (frobStalkIso_frobenius p ℓ h2 hℓ x y n)).symm

/-- **The level determinant of `F_y` is the `ℤ/ℓⁿ⁺¹`-determinant of the stalk Frobenius at `ȳ`.** -/
theorem det_frobenius_level_eq_stalkDet (x : GeometricPoint (UBase (ZMod p)))
    (τ : LevelTrivialization ℓ (fun n => monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) 2)
    (y : closedPoints (UBase (ZMod p))) (n : ℕ) :
    ((levelRep (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) (τ.basis n)
        (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : GL (Fin 2) (ZMod (ℓ ^ (n + 1)))) :
        Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))).det =
      zmodDet (ℓ ^ (n + 1)) (r1StalkFrob p ℓ h2 hℓ y n) := by
  have := Module.Free.of_basis (τ.basis n)
  have := Module.Finite.of_basis (τ.basis n)
  rw [det_levelRep]
  exact (zmodDet_eq_of_addEquiv (frobStalkIso p ℓ h2 hℓ x y n) _ (r1StalkFrob p ℓ h2 hℓ y n)
    (frobStalkIso_frobenius p ℓ h2 hℓ x y n)).symm

/-- **The fibre statement on traces** (named input): at every closed point `y` of `U_{𝔽_p}` and every level `n`, the
`ℤ/ℓⁿ⁺¹`-trace of the geometric Frobenius on the stalk of `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `ȳ` is
`a_{E_y} = #κ(y) + 1 − #E_y(κ(y))`. It involves neither a base point nor `σ`. -/
def StalkFrobeniusTraceR1 : Prop :=
  ∀ (y : closedPoints (UBase (ZMod p))) (n : ℕ),
    zmodTrace (ℓ ^ (n + 1)) (r1StalkFrob p ℓ h2 hℓ y n) =
      ((curveAtPoint (ZMod p) y.1).traceOfFrobenius : ZMod (ℓ ^ (n + 1)))

/-- **The fibre statement on determinants** (named input): the `ℤ/ℓⁿ⁺¹`-determinant of the geometric Frobenius on the
stalk of `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `ȳ` is `#κ(y)`. -/
def StalkFrobeniusDetR1 : Prop :=
  ∀ (y : closedPoints (UBase (ZMod p))) (n : ℕ),
    zmodDet (ℓ ^ (n + 1)) (r1StalkFrob p ℓ h2 hℓ y n) =
      ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ZMod (ℓ ^ (n + 1)))

/-- **`MonodromyFrobeniusTrace` from the fibre statement**: for every `σ` lifting the level actions of `π₁(U, x̄)` on
`R¹toU_*(ℤ/ℓⁿ⁺¹)` (as `exists_monodromy_rep_univ` provides), `Tr σ(F_y) = a_{E_y}` at every closed point. -/
theorem monodromyFrobeniusTrace_of_stalk (hS : StalkFrobeniusTraceR1 p ℓ h2 hℓ)
    (x : GeometricPoint (UBase (ZMod p)))
    (τ : LevelTrivialization ℓ (fun n => monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) 2)
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (levelRep (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) (τ.basis n) g :
          Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j) :
    MonodromyFrobeniusTrace p ℓ x σ := fun y =>
  trace_eq_of_levels _ _ (hσ _) _ fun n =>
    (trace_frobenius_level_eq_stalkTrace p ℓ h2 hℓ x τ y n).trans (hS y n)

/-- **`det σ(F_y) = #κ(y)` from the fibre statement on determinants.** -/
theorem det_monodromy_frobenius_of_stalk (hS : StalkFrobeniusDetR1 p ℓ h2 hℓ)
    (x : GeometricPoint (UBase (ZMod p)))
    (τ : LevelTrivialization ℓ (fun n => monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) 2)
    (σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (levelRep (monodromyModule (ZMod p) h2 ℓ hℓ n 1 x) (τ.basis n) g :
          Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j)
    (y : closedPoints (UBase (ZMod p))) :
    (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
      ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]) :=
  det_eq_of_levels _ _ (hσ _) _ fun n =>
    (det_frobenius_level_eq_stalkDet p ℓ h2 hℓ x τ y n).trans (hS y n)

/-- **The monodromy representation with its Frobenius traces**: given the fibre statement, the continuous
`σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` of `exists_monodromy_rep_univ` has `Tr σ(F_y) = a_{E_y}` at every closed point. -/
theorem exists_monodromy_rep_frobeniusTrace (hS : StalkFrobeniusTraceR1 p ℓ h2 hℓ)
    (x : GeometricPoint (UBase (ZMod p))) :
    ∃ σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ], Continuous σ ∧
      MonodromyFrobeniusTrace p ℓ x σ := by
  obtain ⟨τ, σ, hc, hσ⟩ := exists_monodromy_rep_univ (ZMod p) h2 ℓ hℓ x
  exact ⟨σ, hc, monodromyFrobeniusTrace_of_stalk p ℓ h2 hℓ hS x τ σ hσ⟩

end Frobenius

/-- In characteristic `p ≥ 5`, `2 ≠ 0`. -/
theorem two_ne_zero_zmod_of_five_le {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd two_pos this
  omega

/-- For primes `ℓ ≠ p`, `ℓ ≠ 0` in `𝔽_p`. -/
theorem ell_ne_zero_zmod {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (h : ℓ ≠ p) : (ℓ : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ p).1 h0
  exact h ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1 hd).symm

end RH.WeilFamily
