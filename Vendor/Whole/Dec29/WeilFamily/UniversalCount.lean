import Vendor.Whole.Dec29.WeilFamily.UniversalTower

/-!
# The points of the universal curve over a point of `U`

Tom, 2026-12-29: "build the universal curve for tau too".

Over a point `φ : R → F` of `U` (`F` a field), an `F`-point of `E = Proj (R[X, Y, Z]/(F))` lying over `φ` lands either in
the chart `D₊(Z̄)` or, if not, in `D₊(Ȳ)` with `Z̄/Ȳ ↦ 0`:

* `chartPointsEquiv`: the points landing in `D₊(Z̄)` are the solutions `(x, y)` of `y² = x³ + φ(A) x + φ(B)`
  (Mathlib's `IsOpenImmersion.lift` through `Proj.awayι`, `Spec` fully faithful, `chartQuotEquiv`);
* `infPoints_card`: exactly one point does not land in `D₊(Z̄)`, the point `(0 : 1 : 0)`
  (`Proj.awayι_preimage_basicOpen`: off `D₊(Z̄)` means `z = 0`, then `x³ = 0`);
* **`univFibreCount`**: `UnivFibreCount k` holds when `2 ≠ 0` in `k`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization Stacks.AlgebraicGeometry.ProjPolyChart

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ## Ring maps out of a hypersurface ring -/

section HypHom

variable {R : Type u} [CommRing R] {σ : Type} (f : MvPolynomial σ R) {F : Type u} [CommRing F] (φ : R →+* F)

/-- **Ring maps `R[X_σ]/(f) → F` over `φ : R → F` are the zeros `v ∈ F^σ` of `f`.** -/
def hypHomEquiv :
    {ψ : HypRing f →+* F // ψ.comp (algebraMap R (HypRing f)) = φ} ≃ {v : σ → F // eval₂ φ v f = 0} where
  toFun ψ := ⟨fun j => ψ.1 (Ideal.Quotient.mk _ (X j)), by
    have hc : ψ.1.comp (Ideal.Quotient.mk _) = eval₂Hom φ (fun j => ψ.1 (Ideal.Quotient.mk _ (X j))) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_C]
        exact congrArg (fun g : R →+* F => g r) ψ.2
      · intro j
        simp
    have hf : f ∈ Ideal.span (Set.range fun _ : Unit => f) := Ideal.subset_span ⟨(), rfl⟩
    have h0 : ψ.1 (Ideal.Quotient.mk _ f) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]
    rw [← coe_eval₂Hom, ← hc]
    exact h0⟩
  invFun v := ⟨Ideal.Quotient.lift _ (eval₂Hom φ v.1) (by
      intro a ha
      rw [span_range_unit, Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      rw [map_mul, coe_eval₂Hom, v.2, zero_mul]), by
      refine RingHom.ext fun r => ?_
      rw [RingHom.comp_apply]
      exact (Ideal.Quotient.lift_mk _ _ _).trans (eval₂_C _ _ _)⟩
  left_inv ψ := by
    apply Subtype.ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, coe_eval₂Hom, eval₂_C]
      exact (congrArg (fun g : R →+* F => g r) ψ.2).symm
    · intro j
      simp only [RingHom.comp_apply, Ideal.Quotient.lift_mk, coe_eval₂Hom, eval₂_X]
  right_inv v := by
    apply Subtype.ext
    funext j
    simp only [Ideal.Quotient.lift_mk, coe_eval₂Hom, eval₂_X]

end HypHom

variable (k : Type u) [Field k] {F : Type u} [Field F] [Algebra k F] (φ : Coord k →ₐ[k] F)

/-! ## The two charts over `φ` -/

/-- The affine solutions `y² = x³ + φ(A) x + φ(B)`. -/
abbrev Aff : Type u := {p : F × F // p.2 ^ 2 = p.1 ^ 3 + φ (coordA k) * p.1 + φ (coordB k)}

theorem eval_fZ (v : {j : Fin 3 // j ≠ 2} → F) :
    eval₂ φ.toRingHom v (setOneHom (Coord k) 2 2 (cubic k)) =
      v zy ^ 2 - v zx ^ 3 - φ (coordA k) * v zx - φ (coordB k) := by
  rw [setOne_cubic_Z]
  simp
  ring

theorem eval_fY (v : {j : Fin 3 // j ≠ 1} → F) :
    eval₂ φ.toRingHom v (setOneHom (Coord k) 2 1 (cubic k)) =
      v yz - v yx ^ 3 - φ (coordA k) * (v yx * v yz ^ 2) - φ (coordB k) * v yz ^ 3 := by
  rw [setOne_cubic_Y]
  simp
  ring

/-- The zeros of the chart equation `y² − x³ − Ax − B` are the affine solutions. -/
def affEquivZ :
    {v : {j : Fin 3 // j ≠ 2} → F // eval₂ φ.toRingHom v (setOneHom (Coord k) 2 2 (cubic k)) = 0} ≃ Aff k φ where
  toFun v := ⟨(v.1 zx, v.1 zy), by
    have := v.2
    rw [eval_fZ] at this
    linear_combination this⟩
  invFun p := ⟨fun j => if j.1 = 0 then p.1.1 else p.1.2, by
    rw [eval_fZ]
    simp only [if_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
    linear_combination p.2⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · rfl
    · rfl
    · exact absurd rfl hj
  right_inv p := by
    apply Subtype.ext
    rfl

/-- The structure map `R → S_{(T̄ᵢ)}` of the chart `D₊(T̄ᵢ)`. -/
abbrev chartStr (i : Fin 3) : Coord k →+* Away (curveGrading k) (coordT k i) :=
  (fromZeroRingHom (curveGrading k) (Submonoid.powers (coordT k i))).comp (algebraMap (Coord k) (curveGrading k 0))

theorem awayι_toU (i : Fin 3) :
    Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos ≫ toU' k =
      Spec.map (CommRingCat.ofHom (chartStr k i)) := by
  rw [toU', Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

/-- The chart isomorphism `R[Y_j : j ≠ i]/(F|_{Tᵢ = 1}) ≃ S_{(T̄ᵢ)}` for the cubic. -/
def chartE (i : Fin 3) : HypRing (setOneHom (Coord k) 2 i (cubic k)) ≃+* Away (curveGrading k) (coordT k i) :=
  chartQuotEquiv (R := Coord k) (n := 2) (I := cubicIdeal k) i rfl (cubic_isHomogeneous k)

theorem chartE_algebraMap (i : Fin 3) (r : Coord k) :
    chartE k i (algebraMap (Coord k) (HypRing (setOneHom (Coord k) 2 i (cubic k))) r) = chartStr k i r :=
  chartQuotEquiv_algebraMap (R := Coord k) (n := 2) (I := cubicIdeal k) i rfl (cubic_isHomogeneous k) r

theorem chartE_mk (i : Fin 3) (p : MvPolynomial {j : Fin 3 // j ≠ i} (Coord k)) :
    chartE k i (Ideal.Quotient.mk _ p) = chartQuotHom (Coord k) 2 (cubicIdeal k) i p := rfl

/-- Ring maps out of the chart over `φ` are ring maps out of the dehomogenised hypersurface over `φ`. -/
def chartHomEquiv (i : Fin 3) :
    {ψ : Away (curveGrading k) (coordT k i) →+* F // ψ.comp (chartStr k i) = φ.toRingHom} ≃
      {ψ : HypRing (setOneHom (Coord k) 2 i (cubic k)) →+* F //
        ψ.comp (algebraMap (Coord k) (HypRing (setOneHom (Coord k) 2 i (cubic k)))) = φ.toRingHom} where
  toFun ψ := ⟨ψ.1.comp (chartE k i).toRingHom, by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      chartE_algebraMap]
    exact congrArg (fun g : Coord k →+* F => g r) ψ.2⟩
  invFun ψ := ⟨ψ.1.comp (chartE k i).symm.toRingHom, by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← chartE_algebraMap, RingEquiv.symm_apply_apply]
    exact congrArg (fun g : Coord k →+* F => g r) ψ.2⟩
  left_inv ψ := by
    apply Subtype.ext
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
  right_inv ψ := by
    apply Subtype.ext
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]

/-! ## Points of `E` through a chart -/

/-- The point of `Spec F`. -/
abbrev ptF : Spec (.of F) := default

/-- The `F`-points of `E` over `φ`, written on `Proj (R[X, Y, Z]/(F))` (definitionally `EPoints`). -/
abbrev EPts : Type u :=
  {g : Spec (.of F) ⟶ AlgebraicGeometry.Proj (curveGrading k) // g ≫ toU' k = Spec.map (CommRingCat.ofHom φ.toRingHom)}

/-- `EPoints` is `EPts`. -/
def ePointsEquiv : EPoints k F φ ≃ EPts k φ where
  toFun g := ⟨g.1, g.2⟩
  invFun g := ⟨g.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Algebra k F] in
/-- The point of `Spec A` cut out by `ψ : A → F` contains `t` exactly when `ψ t = 0`. -/
theorem specMap_mem_iff {A : Type u} [CommRing A] (ψ : A →+* F) (t : A) :
    t ∈ ((Spec.map (CommRingCat.ofHom ψ)).base (ptF (F := F))).asIdeal ↔ ψ t = 0 := by
  change ψ t ∈ (ptF (F := F)).asIdeal ↔ _
  have := (ptF (F := F)).isPrime
  rw [Ideal.eq_bot_of_prime (ptF (F := F)).asIdeal, Ideal.mem_bot]

omit [Algebra k F] in
theorem range_sub_awayι (i : Fin 3) (g : Spec (.of F) ⟶ AlgebraicGeometry.Proj (curveGrading k))
    (h : g.base ptF ∈ Proj.basicOpen (curveGrading k) (coordT k i)) :
    Set.range g.base ⊆ Set.range (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos).base := by
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x ptF]
  rw [← Proj.opensRange_awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos] at h
  exact h

omit [Algebra k F] in
theorem specMap_awayι_mem (i : Fin 3) (ψ : Away (curveGrading k) (coordT k i) →+* F) :
    (Spec.map (CommRingCat.ofHom ψ) ≫ Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos).base ptF ∈
      Proj.basicOpen (curveGrading k) (coordT k i) := by
  rw [← Proj.opensRange_awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos]
  exact ⟨_, rfl⟩

/-- **The `F`-points of `E` over `φ` lying in `D₊(T̄ᵢ)` are the ring maps `S_{(T̄ᵢ)} → F` over `φ`.** -/
def throughChart (i : Fin 3) :
    {g : EPts k φ // g.1.base ptF ∈ Proj.basicOpen (curveGrading k) (coordT k i)} ≃
      {ψ : Away (curveGrading k) (coordT k i) →+* F // ψ.comp (chartStr k i) = φ.toRingHom} where
  toFun g := ⟨(Spec.preimage (IsOpenImmersion.lift (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos)
      g.1.1 (range_sub_awayι k i g.1.1 g.2))).hom, by
    set l := IsOpenImmersion.lift (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos)
      g.1.1 (range_sub_awayι k i g.1.1 g.2)
    have hover : l ≫ (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos ≫ toU' k) =
        Spec.map (CommRingCat.ofHom φ.toRingHom) := by
      rw [← Category.assoc, IsOpenImmersion.lift_fac]
      exact g.1.2
    rw [awayι_toU, ← Spec.map_preimage l, ← Spec.map_comp] at hover
    have h := Spec.map_injective hover
    exact congrArg CommRingCat.Hom.hom h⟩
  invFun ψ := ⟨⟨Spec.map (CommRingCat.ofHom ψ.1) ≫ Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos,
      by rw [Category.assoc, awayι_toU, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ψ.2]⟩,
    specMap_awayι_mem k i ψ.1⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (Spec.preimage _).hom) ≫ _ = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]
  right_inv ψ := by
    apply Subtype.ext
    have hl : IsOpenImmersion.lift (Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos)
        (Spec.map (CommRingCat.ofHom ψ.1) ≫ Proj.awayι (curveGrading k) (coordT k i) (coordT_mem k i) one_pos)
        (range_sub_awayι k i _ (specMap_awayι_mem k i ψ.1)) = Spec.map (CommRingCat.ofHom ψ.1) :=
      (IsOpenImmersion.lift_uniq _ _ _ _ rfl).symm
    dsimp only
    rw [hl, Spec.preimage_map]
    rfl

/-! ## The point at infinity -/

/-- `z = Z̄/Ȳ` on the chart `D₊(Ȳ)`. -/
abbrev tZ : Away (curveGrading k) (coordT k 1) := Away.isLocalizationElem (coordT_mem k 1) (coordT_mem k 2)

/-- A point of the chart `D₊(Ȳ)` lies in `D₊(Z̄)` exactly when `z` does not vanish there
(Mathlib's `Proj.awayι_preimage_basicOpen`). -/
theorem awayι_one_mem_Z_iff (x : Spec (.of (Away (curveGrading k) (coordT k 1)))) :
    (Proj.awayι (curveGrading k) (coordT k 1) (coordT_mem k 1) one_pos).base x ∈
      Proj.basicOpen (curveGrading k) (coordT k 2) ↔ tZ k ∉ x.asIdeal := by
  have h := Proj.awayι_preimage_basicOpen (𝒜 := curveGrading k) (f_deg := coordT_mem k 1) (hm := one_pos)
    (g_deg := coordT_mem k 2) (hm' := one_pos)
  have h' := congrArg (fun U => x ∈ U) h
  simp only [eq_iff_iff] at h'
  exact h'

/-- `z` is the class of the chart coordinate `Z/Y`. -/
theorem chartE_one_yz : chartE k 1 (Ideal.Quotient.mk _ (X yz)) = tZ k := by
  rw [chartE_mk, chartQuotHom, RingHom.comp_apply, chartHom_X, chartCoord, Away.map_mk]
  simp only [tZ, Away.isLocalizationElem, pow_one]
  rfl

omit [Algebra k F] in
/-- A point off `D₊(Z̄)` lies in `D₊(Ȳ)` (`E = D₊(Ȳ) ∪ D₊(Z̄)`). -/
theorem mem_Y_of_not_mem_Z (x : AlgebraicGeometry.Proj (curveGrading k))
    (hx : x ∉ Proj.basicOpen (curveGrading k) (coordT k 2)) : x ∈ Proj.basicOpen (curveGrading k) (coordT k 1) := by
  have h : x ∈ (⨆ i : Fin 2, Proj.basicOpen (curveGrading k) (coordT k i.succ)) := by
    rw [iSup_basicOpen_YZ]; trivial
  rw [TopologicalSpace.Opens.mem_iSup] at h
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · exact hi
  · exact absurd hi hx

/-- The points off `D₊(Z̄)` are the points of `D₊(Ȳ)` off `D₊(Z̄)`. -/
def offZEquiv :
    {g : EPts k φ // g.1.base ptF ∉ Proj.basicOpen (curveGrading k) (coordT k 2)} ≃
      {g' : {g : EPts k φ // g.1.base ptF ∈ Proj.basicOpen (curveGrading k) (coordT k 1)} //
        g'.1.1.base ptF ∉ Proj.basicOpen (curveGrading k) (coordT k 2)} where
  toFun g := ⟨⟨g.1, mem_Y_of_not_mem_Z k _ g.2⟩, g.2⟩
  invFun g := ⟨g.1.1, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On `D₊(Ȳ)`, off `D₊(Z̄)` means `z ↦ 0`. -/
theorem not_mem_Z_iff (g' : {g : EPts k φ // g.1.base ptF ∈ Proj.basicOpen (curveGrading k) (coordT k 1)}) :
    g'.1.1.base ptF ∉ Proj.basicOpen (curveGrading k) (coordT k 2) ↔ (throughChart k φ 1 g').1 (tZ k) = 0 := by
  have hg : g'.1.1 = Spec.map (CommRingCat.ofHom (throughChart k φ 1 g').1) ≫
      Proj.awayι (curveGrading k) (coordT k 1) (coordT_mem k 1) one_pos := by
    have := congrArg (fun x => x.1.1) ((throughChart k φ 1).symm_apply_apply g')
    exact this.symm
  rw [hg]
  change (Proj.awayι (curveGrading k) (coordT k 1) (coordT_mem k 1) one_pos).base
    ((Spec.map (CommRingCat.ofHom (throughChart k φ 1 g').1)).base ptF) ∉ _ ↔ _
  rw [awayι_one_mem_Z_iff, not_not, specMap_mem_iff]

/-- The zeros of `z − x³ − Axz² − Bz³` with `z = 0`: only `(0, 0)`. -/
theorem card_infZeros :
    Nat.card {v : {v : {j : Fin 3 // j ≠ 1} → F // eval₂ φ.toRingHom v (setOneHom (Coord k) 2 1 (cubic k)) = 0} //
      v.1 yz = 0} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨⟨⟨0, by rw [eval_fY]; simp⟩, rfl⟩⟩⟩
  have key : ∀ w : {v : {v : {j : Fin 3 // j ≠ 1} → F //
      eval₂ φ.toRingHom v (setOneHom (Coord k) 2 1 (cubic k)) = 0} // v.1 yz = 0}, w.1.1 = 0 := by
    intro w
    have h1 := w.1.2
    have h2 := w.2
    rw [eval_fY, h2] at h1
    have hx : w.1.1 yx ^ 3 = 0 := by linear_combination -h1
    have hx' : w.1.1 yx = 0 := pow_eq_zero_iff (by norm_num) |>.1 hx
    funext j
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact hx'
    · exact absurd rfl hj
    · exact h2
  apply Subtype.ext
  apply Subtype.ext
  rw [key a, key b]

/-- **Exactly one `F`-point of `E` over `φ` lies off `D₊(Z̄)`**: the point `(0 : 1 : 0)`. -/
theorem card_offZ :
    Nat.card {g : EPts k φ // g.1.base ptF ∉ Proj.basicOpen (curveGrading k) (coordT k 2)} = 1 := by
  rw [Nat.card_congr ((offZEquiv k φ).trans (Equiv.subtypeEquiv (throughChart k φ 1)
    (q := fun ψ => ψ.1 (tZ k) = 0) (not_mem_Z_iff k φ)))]
  rw [Nat.card_congr (Equiv.subtypeEquiv ((chartHomEquiv k φ 1).trans (hypHomEquiv _ _))
    (q := fun v => v.1 yz = 0) (fun ψ => by
      change _ ↔ ψ.1 (chartE k 1 (Ideal.Quotient.mk _ (X yz))) = 0
      rw [chartE_one_yz]))]
  exact card_infZeros k φ

/-! ## The count -/

/-- **The `F`-points of `E` over `φ` in `D₊(Z̄)` are the affine solutions.** -/
def chartPointsEquiv :
    {g : EPts k φ // g.1.base ptF ∈ Proj.basicOpen (curveGrading k) (coordT k 2)} ≃ Aff k φ :=
  (throughChart k φ 2).trans (((chartHomEquiv k φ 2).trans (hypHomEquiv _ _)).trans (affEquivZ k φ))

/-- `W(F) ≃ 1 + {solutions}` for an elliptic Weierstrass curve. -/
def pointOptionEquiv {W : WeierstrassCurve F} [W.IsElliptic] :
    W.toAffine.Point ≃ Option {p : F × F // W.toAffine.Equation p.1 p.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 (WeierstrassCurve.Affine.equation_iff_nonsingular.mp p.2)
  left_inv P := by cases P <;> rfl
  right_inv p := by cases p <;> rfl

/-- The equation of the fibre is `y² = x³ + φ(A) x + φ(B)`. -/
def fibreEquationEquiv : {p : F × F // (fibre k F φ).toAffine.Equation p.1 p.2} ≃ Aff k φ :=
  Equiv.subtypeEquivRight fun p => by
    rw [fibre_eq, WeierstrassCurve.Affine.equation_iff']
    simp only [RH.TowerCancellation.shortW]
    constructor <;> intro h <;> linear_combination h

/-- **`#E_φ(F) = #W_φ(F)`** for a finite field `F` with `2 ≠ 0`. -/
theorem card_EPoints [Finite F] (h2 : (2 : F) ≠ 0) :
    Nat.card (EPoints k F φ) = Nat.card (fibre k F φ).toAffine.Point := by
  classical
  have := fibre_isElliptic k F h2 φ
  have hfin : Finite {g : EPts k φ // g.1.base ptF ∈ Proj.basicOpen (curveGrading k) (coordT k 2)} :=
    Finite.of_equiv _ (chartPointsEquiv k φ).symm
  have hfin' : Finite {g : EPts k φ // g.1.base ptF ∉ Proj.basicOpen (curveGrading k) (coordT k 2)} :=
    Nat.finite_of_card_ne_zero (by rw [card_offZ]; exact one_ne_zero)
  rw [Nat.card_congr (ePointsEquiv k φ), Nat.card_congr (Equiv.sumCompl
      (fun g : EPts k φ => g.1.base ptF ∈ Proj.basicOpen (curveGrading k) (coordT k 2))).symm, Nat.card_sum, card_offZ,
    Nat.card_congr (chartPointsEquiv k φ), Nat.card_congr pointOptionEquiv,
    Nat.card_congr (Equiv.optionCongr (fibreEquationEquiv k φ)), Finite.card_option]

/-- **`UnivFibreCount k` holds when `2 ≠ 0` in `k`.** -/
theorem univFibreCount (h2 : (2 : k) ≠ 0) : UnivFibreCount k := by
  intro F _ _ _ φ
  have h2F : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap k F 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero_iff _ (algebraMap k F).injective).2 h2
  exact card_EPoints k φ h2F

section Tower

open ComplexConjugate Finset RH.TowerCancellation RH.WeilDischarge RH.WeilHodge

/-- **Tau's tower sum over the universal curve, with smoothness and the fibre count proved**: the one input left is
geometric irreducibility of the fibres `E_φ`. -/
theorem towerSum_eq_sum_sym10_H1_univ_count {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : n ≠ 0)
    (hI : UnivFibreGeomIrred (ZMod p)) :
    (∃ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
        ∀ φ, WeilMultisets (GaloisField p n) (EFibre (ZMod p) (GaloisField p n) φ) 1 (A φ)) ∧
    ∀ A : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℕ → Multiset ℂ,
      (∀ φ, WeilMultisets (GaloisField p n) (EFibre (ZMod p) (GaloisField p n) φ) 1 (A φ)) →
      ∃ π : (Coord (ZMod p) →ₐ[ZMod p] GaloisField p n) → ℂ,
        (∀ φ, A φ 1 = {π φ, conj (π φ)} ∧ ‖π φ‖ = √((p : ℝ) ^ n)) ∧
        (towerSum p n : ℂ) = ∑ᶠ φ, ∑ s ∈ range 11, π φ ^ s * conj (π φ) ^ (10 - s) :=
  towerSum_eq_sum_sym10_H1_univ_smooth hp hn (univFibreCount (ZMod p) (two_ne_zero_zmod hp)) hI

end Tower

end RH.WeilFamily
