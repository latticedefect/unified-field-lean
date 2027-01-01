import Vendor.Whole.Jan01.PrimeTuples.FrobeniusLift
import Vendor.Whole.Jan01.PrimeTuples.GenusBound

/-!
# The twisted counts of the family cover as Frobenius classes at `t = c`

Step 2c of `dag/plans/2027-01-01_prime_tuples_every_degree.md`.

Let `k` be a finite field with `Q` elements, `K = k̄`, `gᵢ ∈ k[X]` monic of degree `n ≥ 2`, distinct, `M` the splitting field
of `∏ᵢ (gᵢ(X) + t)` over `K(t)` (`familyCover`), Galois with group `G`, with the roots enumerated as `ρ i a`, and `ψ` a lift of
`t ↦ t^Q` to `M` with `ψ(ρ) = ρ^Q`. For `C` the class of `τ ∈ G` acting as an `n`-cycle on the roots of every factor
(`cycleClass`), the twisted counts `N_τ = #{W : ψ^*W = τW}` summed over `C` count the prime tuples on the line:
`|G| · #{c ∈ k : every gᵢ + c irreducible} ≤ Σ_{τ ∈ C} N_τ ≤ |G| · (#{c good} + #{c ∈ k : ∏ᵢ (gᵢ + c) inseparable} + 1)`
(`RH.PrimeTuples.frobenius_class_count`).

Proof.
* A place `W` with `ψ^*W = τW` lies over a fixed point of `t ↦ t^Q` on the line; these are the `Q` points `t = c`, `c ∈ k`,
  and one more (`AlgebraicCurve.RationalFunctionField.finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow`).
  Over a fixed point `P`, `Σ_{W | P} #{τ : ψ^*W = τW} = Σ_{W | P} |Stab W| = |G|` (the orbit count of P2M's
  `finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard`, fibre by fibre).
* Residues (`frob_data`). Over `t = c`, the roots `ρᵢₐ` lie in `O_W`, their residues `βᵢₐ ∈ κ(W)` are roots of `gᵢ + c`,
  distinct when `gᵢ + c` is separable (GenusBound's `root_mem`, `isRoot_liftFactor`, `not_separable_map_of_isRoot`). Since
  `κ(W) = K` and `ψ` is `K`-linear, `ψ^*W = τW` gives `r_W(ψ y) = r_W(τ⁻¹ y)` (`residue_twist`); at `y = ρᵢₐ`,
  `βᵢ,σ⁻¹(a) = βᵢₐ^Q` where `τ ρᵢₐ = ρᵢ,σ(a)`: `σ⁻¹` is the Frobenius on the roots of `gᵢ + c`.
* Over `𝔽_Q`, `x ↦ x^Q` has one orbit on the roots of an irreducible `f` (`sameCycle_of_irreducible`: `#k⟮x⟯ = Q^{deg f}` and
  `k⟮x⟯` lies in the roots of `X^{Q^d} − X`), and one orbit on `deg f` distinct roots makes `f` irreducible
  (`irreducible_of_sameCycle`). So over a good `c` every `τ` with `ψ^*W = τW` is in `C` and the fibre gives `|G|`; over a
  separable `c` that is not good no such `τ` is in `C` and the fibre gives `0`; the inseparable `c` and the last fixed point
  give at most `|G|` each.

The hypothesis `hinj` (the `gᵢ` distinct) is carried by the statement but not used: the upper bound counts the good and the
inseparable points separately, so it needs no "good implies separable".
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace RH.PrimeTuples

open Polynomial

variable {k : Type} [Field k] [Fintype k]

namespace FrobeniusClasses

section Perm

/-- A cycle with full support joins every two points. -/
theorem sameCycle_of_isCycle {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : π.IsCycle ∧ π.support = Finset.univ) (a b : Fin n) : π.SameCycle a b := by
  have hx : ∀ x, π x ≠ x := fun x => Equiv.Perm.mem_support.mp (h.2 ▸ Finset.mem_univ x)
  exact h.1.sameCycle (hx a) (hx b)

/-- A permutation of `n ≥ 2` points joining every two points is a cycle with full support. -/
theorem isCycle_of_sameCycle {n : ℕ} (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)}
    (h : ∀ a b, π.SameCycle a b) : π.IsCycle ∧ π.support = Finset.univ := by
  have hx : ∀ x, π x ≠ x := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y : Fin n, y ≠ x := by
      by_cases h0 : x = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h' => h0 h'.symm⟩
    obtain ⟨i, hi⟩ := h x y
    rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx i] at hi
    exact hy hi.symm
  refine ⟨⟨⟨0, by omega⟩, hx _, fun y _ => h _ y⟩, ?_⟩
  ext x
  simp only [Finset.mem_univ, iff_true]
  exact Equiv.Perm.mem_support.mpr (hx x)

theorem pow_apply_eq_iterate {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) (a : Fin n) :
    (π ^ j) a = π^[j] a := by
  rw [Equiv.Perm.coe_pow]

end Perm

section FiniteField

variable {F : Type*} [Field F] [Algebra k F]

theorem frob_pow_apply (j : ℕ) (y : F) :
    (FiniteField.frobeniusAlgHom k F ^ j) y = y ^ Fintype.card k ^ j := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, AlgHom.mul_apply, FiniteField.frobeniusAlgHom_apply, ih, ← pow_mul, pow_succ, mul_comm]

/-- `p(x^{Q^j}) = p(x)^{Q^j}` for `p ∈ k[X]`. -/
theorem aeval_pow_card_pow (p : k[X]) (x : F) (j : ℕ) :
    aeval (x ^ Fintype.card k ^ j) p = aeval x p ^ Fintype.card k ^ j := by
  rw [← frob_pow_apply, ← frob_pow_apply, Polynomial.aeval_algHom_apply]

/-- A root `x` of an irreducible `f ∈ k[X]` with `x^{Q^d} = x` has `deg f ≤ d`: `k⟮x⟯` has `Q^{deg f}` elements, all roots of
`X^{Q^d} − X`. -/
theorem natDegree_le_of_pow_card_pow_eq {f : k[X]} (hf : Irreducible f) {x : F} (hx : aeval x f = 0) {d : ℕ}
    (hd : 0 < d) (hxd : x ^ Fintype.card k ^ d = x) : f.natDegree ≤ d := by
  classical
  have hint : IsIntegral k x := (IsAlgebraic.isIntegral ⟨f, hf.ne_zero, hx⟩)
  have hmin : (minpoly k x).natDegree = f.natDegree := by
    rw [← minpoly.eq_of_irreducible hf hx, natDegree_mul_C]
    exact inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have hfr : Module.finrank k (IntermediateField.adjoin k ({x} : Set F)) = f.natDegree := by
    rw [IntermediateField.adjoin.finrank hint, hmin]
  have : FiniteDimensional k (IntermediateField.adjoin k ({x} : Set F)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : Finite (IntermediateField.adjoin k ({x} : Set F)) := Module.finite_of_finite k
  let : Fintype (IntermediateField.adjoin k ({x} : Set F)) := Fintype.ofFinite _
  have hcard : Fintype.card (IntermediateField.adjoin k ({x} : Set F)) = Fintype.card k ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := k), hfr]
  -- every element of `k⟮x⟯` is fixed by `y ↦ y^{Q^d}`
  have hfix : ∀ y ∈ IntermediateField.adjoin k ({x} : Set F), y ^ Fintype.card k ^ d = y := by
    intro y hy
    have hy' : y ∈ Algebra.adjoin k ({x} : Set F) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
      exact hy
    have hle : Algebra.adjoin k ({x} : Set F) ≤
        AlgHom.equalizer (FiniteField.frobeniusAlgHom k F ^ d) (AlgHom.id k F) := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      show (FiniteField.frobeniusAlgHom k F ^ d) x = x
      rw [frob_pow_apply, hxd]
    have := hle hy'
    rw [AlgHom.mem_equalizer, frob_pow_apply] at this
    exact this
  have hQ1 : 1 < Fintype.card k := Fintype.one_lt_card
  have hQd : 1 < Fintype.card k ^ d := Nat.one_lt_pow hd.ne' hQ1
  set R : F[X] := X ^ Fintype.card k ^ d - X with hR
  have hR0 : R ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hQd
  have hRdeg : R.natDegree = Fintype.card k ^ d := FiniteField.X_pow_card_sub_X_natDegree_eq F hQd
  have hsub : (Finset.univ.image fun y : IntermediateField.adjoin k ({x} : Set F) => (y : F)).val ⊆ R.roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_image] at hz
    obtain ⟨y, -, rfl⟩ := hz
    rw [mem_roots hR0, IsRoot, hR, eval_sub, eval_pow, eval_X, hfix y y.2, sub_self]
  have h1 := card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, hcard, hRdeg] at h1
  exact (Nat.pow_le_pow_iff_right hQ1).mp h1

/-- **Irreducible, so one Frobenius orbit.** If `f ∈ k[X]` is irreducible of degree `n`, `β : Fin n → F` are roots of `f` and
`π` is the Frobenius on them, `β (π a) = β a ^ Q`, then `π` joins every two points. -/
theorem sameCycle_of_irreducible {n : ℕ} {f : k[X]} (hf : Irreducible f) (hdeg : f.natDegree = n)
    (β : Fin n → F) (π : Equiv.Perm (Fin n)) (hβ : ∀ a, β (π a) = β a ^ Fintype.card k)
    (hroot : ∀ a, aeval (β a) f = 0) (a b : Fin n) : π.SameCycle a b := by
  classical
  have hpow : ∀ j : ℕ, ∀ a, β (π^[j] a) = β a ^ Fintype.card k ^ j := by
    intro j
    induction j with
    | zero => intro a; simp
    | succ j ih =>
      intro a
      rw [Function.iterate_succ_apply', hβ, ih, ← pow_mul, pow_succ]
  set d := Function.minimalPeriod π a with hd
  have hper : a ∈ Function.periodicPts π := by
    refine ⟨orderOf π, orderOf_pos π, ?_⟩
    show π^[orderOf π] a = a
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hd0 : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hda : π^[d] a = a := Function.isPeriodicPt_minimalPeriod π a
  have hxd : β a ^ Fintype.card k ^ d = β a := by rw [← hpow, hda]
  have hnd : n ≤ d := hdeg ▸ natDegree_le_of_pow_card_pow_eq hf (hroot a) hd0 hxd
  have hinj : Set.InjOn (fun j => π^[j] a) (Finset.range d : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.coe_range] at hi hj
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj hij
  have himg : (Finset.range d).image (fun j => π^[j] a) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : ((Finset.range d).image (fun j => π^[j] a)).card ≤ n := by
      simpa using Finset.card_le_univ ((Finset.range d).image (fun j => π^[j] a))
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle ⊢
    rw [Fintype.card_fin]
    omega
  have hb : b ∈ (Finset.range d).image (fun j => π^[j] a) := himg ▸ Finset.mem_univ b
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hb
  exact ⟨j, by rw [zpow_natCast, pow_apply_eq_iterate, hj]⟩

/-- **One Frobenius orbit on distinct roots, so irreducible.** If `f ∈ k[X]` has degree `n > 0` and `n` distinct roots
`β : Fin n → F` on which the Frobenius `π`, `β (π a) = β a ^ Q`, joins every two points, then `f` is irreducible. -/
theorem irreducible_of_sameCycle {n : ℕ} (hn : 0 < n) {f : k[X]} (hdeg : f.natDegree = n)
    (β : Fin n → F) (hinj : Function.Injective β) (π : Equiv.Perm (Fin n))
    (hβ : ∀ a, β (π a) = β a ^ Fintype.card k) (hroot : ∀ a, aeval (β a) f = 0)
    (htr : ∀ a b, π.SameCycle a b) : Irreducible f := by
  classical
  have hpow : ∀ j : ℕ, ∀ a, β ((π ^ j) a) = β a ^ Fintype.card k ^ j := by
    intro j
    induction j with
    | zero => intro a; simp
    | succ j ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, hβ, ih, ← pow_mul, pow_succ]
  set a₀ : Fin n := ⟨0, hn⟩
  have hdeg_le : ∀ p : k[X], p ≠ 0 → aeval (β a₀) p = 0 → n ≤ p.natDegree := by
    intro p hp0 hp
    have hall : ∀ b, aeval (β b) p = 0 := by
      intro b
      obtain ⟨j, -, hj⟩ := (htr a₀ b).exists_pow_eq'
      rw [← hj, hpow, aeval_pow_card_pow, hp, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
    have hp' : p.map (algebraMap k F) ≠ 0 := Polynomial.map_ne_zero hp0
    have hsub : (Finset.univ.image β).val ⊆ (p.map (algebraMap k F)).roots := by
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      obtain ⟨b, -, rfl⟩ := hz
      rw [mem_roots hp', IsRoot, eval_map_algebraMap]
      exact hall b
    have h1 := card_le_degree_of_subset_roots hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      natDegree_map] at h1
    exact h1
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
    omega
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hp0 : p ≠ 0 := by rintro rfl; simp at hpq; exact hf0 hpq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hpq; exact hf0 hpq
    have hsum : f.natDegree = p.natDegree + q.natDegree := by rw [hpq, natDegree_mul hp0 hq0]
    have hr : aeval (β a₀) p * aeval (β a₀) q = 0 := by rw [← map_mul, ← hpq, hroot]
    rcases mul_eq_zero.mp hr with h | h
    · right
      have := hdeg_le p hp0 h
      rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hq0]
      norm_cast
      omega
    · left
      have := hdeg_le q hq0 h
      rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hp0]
      norm_cast
      omega

end FiniteField

section Place

open AlgebraicCurve

variable {m n : ℕ} {g : Fin m → k[X]}

omit [Fintype k] in
/-- `y ∈ O_{τW} ↔ τ⁻¹ y ∈ O_W`. -/
theorem mem_ofAlgAut_smul_iff (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g)
    (W : Place (Kbar k) (familyCover k g)) (y : familyCover k g) :
    y ∈ (SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W).toValuationSubring ↔
      τ.symm y ∈ W.toValuationSubring := by
  rw [SemilinearAut.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    SemilinearAut.inv_smul_def, SemilinearAut.toRingAut_ofAlgAut]
  rfl

omit [Fintype k] in
/-- `ψ^*W = τW` says `ψ y ∈ O_W ↔ τ⁻¹ y ∈ O_W`. -/
theorem fix_iff (ψ : familyCover k g →ₐ[Kbar k] familyCover k g) (hψi : ψ.toRingHom.IsIntegral)
    (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) (W : Place (Kbar k) (familyCover k g))
    (hτ : W.restrictAlong ψ hψi = SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W)
    (y : familyCover k g) : ψ y ∈ W.toValuationSubring ↔ τ.symm y ∈ W.toValuationSubring := by
  rw [← mem_ofAlgAut_smul_iff, ← hτ]
  rfl

/-- In a valuation ring, `x` is a unit iff `x ≠ 0` and `x⁻¹` is in it. -/
theorem isUnit_mk_iff {E : Type*} [Field E] (O : ValuationSubring E) {x : E} (hx : x ∈ O) :
    IsUnit (⟨x, hx⟩ : O) ↔ x ≠ 0 ∧ x⁻¹ ∈ O := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : x * ((u⁻¹ : Oˣ) : O) = 1 := by
      have := congrArg Subtype.val u.mul_inv
      rw [hu] at this
      exact this
    have hx0 : x ≠ 0 := by rintro rfl; simp at h1
    refine ⟨hx0, ?_⟩
    have : (((u⁻¹ : Oˣ) : O) : E) = x⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [← this]
    exact ((u⁻¹ : Oˣ) : O).2
  · rintro ⟨hx0, hinv⟩
    exact IsUnit.of_mul_eq_one (⟨x⁻¹, hinv⟩ : O) (Subtype.ext (mul_inv_cancel₀ hx0))

omit [Fintype k] in
/-- **Residues under the twist.** If `ψ y ∈ O_W ↔ τ⁻¹ y ∈ O_W` for all `y` (that is `ψ^*W = τW`), then `ψ y` and `τ⁻¹ y` have
the same residue at `W`: both are `K`-linear and `κ(W) = K`. -/
theorem residue_twist (W : Place (Kbar k) (familyCover k g)) (ψ : familyCover k g →ₐ[Kbar k] familyCover k g)
    (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g)
    (hfix : ∀ y, ψ y ∈ W.toValuationSubring ↔ τ.symm y ∈ W.toValuationSubring) {y : familyCover k g}
    (h1 : ψ y ∈ W.toValuationSubring) (h2 : τ.symm y ∈ W.toValuationSubring) :
    IsLocalRing.residue W.toValuationSubring ⟨ψ y, h1⟩ =
      IsLocalRing.residue W.toValuationSubring ⟨τ.symm y, h2⟩ := by
  have hrat : W.IsRational := Place.isRational_of_isAlgClosed W
  obtain ⟨a, ha⟩ := hrat (IsLocalRing.residue W.toValuationSubring ⟨τ.symm y, h2⟩)
  set A : familyCover k g := algebraMap (Kbar k) (familyCover k g) a with hAdef
  have hA : A ∈ W.toValuationSubring := W.algebraMap_mem' a
  have hz : τ.symm y - A ∈ W.toValuationSubring := sub_mem h2 hA
  have hw : ψ y - A ∈ W.toValuationSubring := sub_mem h1 hA
  have hzm : (⟨τ.symm y - A, hz⟩ : W.toValuationSubring) ∈ IsLocalRing.maximalIdeal _ := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    have hs : (⟨τ.symm y - A, hz⟩ : W.toValuationSubring) =
        ⟨τ.symm y, h2⟩ - algebraMap (Kbar k) W.toValuationSubring a := rfl
    rw [hs, map_sub, ← ha, sub_eq_zero]
    rfl
  have hτA : τ A = A := by
    rw [hAdef, IsScalarTower.algebraMap_apply (Kbar k) (RatFunc (Kbar k)) (familyCover k g), τ.commutes]
  have hwz : ψ y - A = ψ (τ (τ.symm y - A)) := by
    rw [map_sub, map_sub, τ.apply_symm_apply, hτA, hAdef, ψ.commutes]
  have hwm : (⟨ψ y - A, hw⟩ : W.toValuationSubring) ∈ IsLocalRing.maximalIdeal _ := by
    by_contra hnot
    have hu : IsUnit (⟨ψ y - A, hw⟩ : W.toValuationSubring) := by
      by_contra hnu
      exact hnot hnu
    obtain ⟨hw0, hwinv⟩ := (isUnit_mk_iff _ hw).mp hu
    have hz0 : τ.symm y - A ≠ 0 := by
      intro h0
      apply hw0
      rw [hwz, h0, map_zero, map_zero]
    have hψinv : ψ (τ (τ.symm y - A)⁻¹) = (ψ y - A)⁻¹ := by
      rw [map_inv₀, map_inv₀, ← hwz]
    have h3 := (hfix (τ (τ.symm y - A)⁻¹)).mp (by rw [hψinv]; exact hwinv)
    rw [τ.symm_apply_apply] at h3
    have hzu : IsUnit (⟨τ.symm y - A, hz⟩ : W.toValuationSubring) := (isUnit_mk_iff _ hz).mpr ⟨hz0, h3⟩
    exact hzm hzu
  have hs : (⟨ψ y, h1⟩ : W.toValuationSubring) = ⟨ψ y - A, hw⟩ + algebraMap (Kbar k) W.toValuationSubring a :=
    Subtype.ext (by
      show ψ y = (ψ y - A) + A
      ring)
  rw [hs, map_add, (IsLocalRing.residue_eq_zero_iff _).mpr hwm, zero_add, ← ha]
  rfl

omit [Fintype k] in
/-- Every Galois element permutes the roots of each factor. -/
theorem exists_perm (ρ : Fin m → Fin n → familyCover k g)
    (hρ : ∀ i, (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) (i : Fin m) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a, τ (ρ i a) = ρ i (σ a) := by
  have h : ∀ a, ∃ b, τ (ρ i a) = ρ i b := by
    intro a
    have h0 : aeval (ρ i a) (familyFactor k g i) = 0 := by
      rw [aeval_def, ← eval_map, hρ i]
      exact FrobeniusLift.eval_prod_X_sub_C_self (ρ i) a
    have h1 : aeval (τ (ρ i a)) (familyFactor k g i) = 0 := by
      rw [Polynomial.aeval_algHom_apply τ (ρ i a), h0, map_zero]
    rw [aeval_def, ← eval_map, hρ i, eval_prod] at h1
    obtain ⟨b, -, hb⟩ := Finset.prod_eq_zero_iff.mp h1
    exact ⟨b, by rwa [eval_sub, eval_X, eval_C, sub_eq_zero] at hb⟩
  choose s hs using h
  have hsinj : Function.Injective s := by
    intro a a' haa
    have : ρ i a = ρ i a' := τ.injective (by rw [hs, hs, haa])
    exact congrArg Prod.snd (hρinj (a₁ := (i, a)) (a₂ := (i, a')) this)
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hsinj), hs⟩

/-- **The Frobenius at a twisted fixed place over `t = c`.** For `W` over `t = c`, `c ∈ k`, with `ψ^*W = τW`, the residues
`βᵢₐ` of the roots `ρᵢₐ` (in the residue field `κ(W)`, a `k`-algebra) are roots of `gᵢ + c`, distinct if `gᵢ + c` is
separable, and `τ ρᵢₐ = ρᵢ,σ(a)` gives `βᵢ,σ⁻¹(b) = βᵢ_b^Q`. -/
theorem frob_data (hn : 1 ≤ n) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (ρ : Fin m → Fin n → familyCover k g)
    (hρ : ∀ i, (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (ψ : familyCover k g →ₐ[Kbar k] familyCover k g) (hψi : ψ.toRingHom.IsIntegral)
    (hψρ : ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k) (c : k) (W : Place (Kbar k) (familyCover k g))
    (hW : W.restrict (RatFunc (Kbar k)) =
      RationalFunctionField.placeOfPoint (Kbar k) (algebraMap k (Kbar k) c))
    (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g)
    (hτ : W.restrictAlong ψ hψi = SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (β : Fin m → Fin n → F),
      (∀ i b, aeval (β i b) (g i + C c) = 0) ∧
      (∀ i, (g i + C c).Separable → Function.Injective (β i)) ∧
      ∀ i (σ : Equiv.Perm (Fin n)), (∀ a, τ (ρ i a) = ρ i (σ a)) →
        ∀ b, β i (σ⁻¹ b) = β i b ^ Fintype.card k := by
  classical
  obtain ⟨ht, hc⟩ := GenusBound.residue_X_of_restrict_eq W (algebraMap k (Kbar k) c) hW
  have hroot : ∀ i b, aeval (ρ i b) (familyFactor k g i) = 0 := by
    intro i b
    rw [aeval_def, ← eval_map, hρ i]
    exact FrobeniusLift.eval_prod_X_sub_C_self (ρ i) b
  have hmem : ∀ i b, ρ i b ∈ W.toValuationSubring := fun i b =>
    GenusBound.root_mem g W ht hn hg i (hroot i b)
  let : Algebra k W.ResidueField :=
    ((algebraMap (Kbar k) W.ResidueField).comp (algebraMap k (Kbar k))).toAlgebra
  have hmapeq : ∀ i, (g i + C c).map (algebraMap k W.ResidueField) =
      (GenusBound.liftFactor g W ht i).map (IsLocalRing.residue W.toValuationSubring) := by
    intro i
    rw [GenusBound.map_residue_liftFactor g W ht _ hc i, RingHom.algebraMap_toAlgebra, ← Polynomial.map_map,
      Polynomial.map_add, Polynomial.map_C]
  refine ⟨W.ResidueField, inferInstance, inferInstance,
    fun i b => IsLocalRing.residue W.toValuationSubring ⟨ρ i b, hmem i b⟩, ?_, ?_, ?_⟩
  · intro i b
    rw [aeval_def, ← eval_map, hmapeq i]
    exact (GenusBound.isRoot_liftFactor g W ht i (hroot i b) (hmem i b)).map
  · intro i hsep a a' haa'
    by_contra hne
    refine GenusBound.not_separable_map_of_isRoot (IsLocalRing.residue W.toValuationSubring)
      (GenusBound.liftFactor g W ht i) (a := ⟨ρ i a, hmem i a⟩) (b := ⟨ρ i a', hmem i a'⟩) ?_
      (GenusBound.isRoot_liftFactor g W ht i (hroot i a) (hmem i a))
      (GenusBound.isRoot_liftFactor g W ht i (hroot i a') (hmem i a')) haa' ?_
    · intro h
      apply hne
      have h' : ρ i a = ρ i a' := congrArg Subtype.val h
      exact congrArg Prod.snd (hρinj (a₁ := (i, a)) (a₂ := (i, a')) h')
    · rw [← hmapeq i]
      exact hsep.map
  · intro i σ hσ b
    have hfix := fix_iff ψ hψi τ W hτ
    have hsb : τ.symm (ρ i b) = ρ i (σ⁻¹ b) := by
      rw [AlgEquiv.symm_apply_eq, hσ, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have h1 : ψ (ρ i b) ∈ W.toValuationSubring := by
      rw [hψρ]
      exact pow_mem (hmem i b) _
    have h2 : τ.symm (ρ i b) ∈ W.toValuationSubring := (hfix _).mp h1
    have key := residue_twist W ψ τ hfix h1 h2
    have e1 : (⟨ρ i (σ⁻¹ b), hmem i _⟩ : W.toValuationSubring) = ⟨τ.symm (ρ i b), h2⟩ :=
      Subtype.ext hsb.symm
    have e2 : (⟨ψ (ρ i b), h1⟩ : W.toValuationSubring) = ⟨ρ i b, hmem i b⟩ ^ Fintype.card k :=
      Subtype.ext ((hψρ i b).trans
        (SubmonoidClass.coe_pow (⟨ρ i b, hmem i b⟩ : W.toValuationSubring) (Fintype.card k)).symm)
    show IsLocalRing.residue _ _ = IsLocalRing.residue _ _ ^ _
    rw [e1, ← key, e2, map_pow]

/-- Over a good `c`, every `τ` with `ψ^*W = τW` at a place `W` over `t = c` is in the cycle class. -/
theorem mem_cycleClass_of_irreducible (hn : 2 ≤ n) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (ρ : Fin m → Fin n → familyCover k g)
    (hρ : ∀ i, (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (ψ : familyCover k g →ₐ[Kbar k] familyCover k g) (hψi : ψ.toRingHom.IsIntegral)
    (hψρ : ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k) (c : k) (hc : ∀ i, Irreducible (g i + C c))
    (W : Place (Kbar k) (familyCover k g))
    (hW : W.restrict (RatFunc (Kbar k)) =
      RationalFunctionField.placeOfPoint (Kbar k) (algebraMap k (Kbar k) c))
    (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g)
    (hτ : W.restrictAlong ψ hψi = SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W) :
    τ ∈ cycleClass ρ := by
  obtain ⟨F, _, _, β, hroot, -, hfrob⟩ := frob_data (by omega) hg ρ hρ hρinj ψ hψi hψρ c W hW τ hτ
  intro i
  obtain ⟨σ, hσ⟩ := exists_perm ρ hρ hρinj τ i
  refine ⟨σ, hσ, isCycle_of_sameCycle hn fun a b => ?_⟩
  have hdeg : (g i + C c).natDegree = n := by rw [natDegree_add_C, (hg i).2]
  exact Equiv.Perm.sameCycle_inv.mp
    (sameCycle_of_irreducible (hc i) hdeg (β i) σ⁻¹ (hfrob i σ hσ) (hroot i) a b)

/-- Over a separable `c`, a `τ` in the cycle class with `ψ^*W = τW` at a place `W` over `t = c` makes `c` good. -/
theorem irreducible_of_mem_cycleClass (hn : 2 ≤ n) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n)
    (ρ : Fin m → Fin n → familyCover k g)
    (hρ : ∀ i, (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (ψ : familyCover k g →ₐ[Kbar k] familyCover k g) (hψi : ψ.toRingHom.IsIntegral)
    (hψρ : ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k) (c : k) (hsep : (∏ i, (g i + C c)).Separable)
    (W : Place (Kbar k) (familyCover k g))
    (hW : W.restrict (RatFunc (Kbar k)) =
      RationalFunctionField.placeOfPoint (Kbar k) (algebraMap k (Kbar k) c))
    (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g)
    (hτ : W.restrictAlong ψ hψi = SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W)
    (hC : τ ∈ cycleClass ρ) : ∀ i, Irreducible (g i + C c) := by
  obtain ⟨F, _, _, β, hroot, hinj, hfrob⟩ := frob_data (by omega) hg ρ hρ hρinj ψ hψi hψρ c W hW τ hτ
  intro i
  obtain ⟨π, hπ, hcyc⟩ := hC i
  have hsepi : (g i + C c).Separable := hsep.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hdeg : (g i + C c).natDegree = n := by rw [natDegree_add_C, (hg i).2]
  exact irreducible_of_sameCycle (by omega) hdeg (β i) (hinj i hsepi) π⁻¹ (hfrob i π hπ) (hroot i)
    fun a b => Equiv.Perm.sameCycle_inv.mpr (sameCycle_of_isCycle hcyc a b)

end Place

end FrobeniusClasses

open AlgebraicCurve FrobeniusClasses
open P2MW.S_AlgebraicCurve_finrank_mul_natCard_fixedPoints_restrictAlong_eq_sum_natCard.AlgebraicCurve.BombieriCount
  (galPlaceAction restrict_restrictAlong restrict_gal_smul sum_fiberOver_card_stabilizer card_filter_smul_eq)

/-- **The twisted counts over the cycle class count the prime tuples on the line.** With `G = Gal(M/K(t))`, `C` the class of
elements acting as an `n`-cycle on the roots of every `gᵢ + t` and `N_τ = #{W : ψ^*W = τW}`,
`|G| · #{c ∈ k : every gᵢ + c irreducible} ≤ Σ_{τ ∈ C} N_τ ≤ |G| · (#{c good} + #{c : ∏ᵢ (gᵢ + c) inseparable} + 1)`. -/
theorem frobenius_class_count {m n : ℕ} (hn : 2 ≤ n) (g : Fin m → k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hinj : Function.Injective g)
    [IsGalois (RatFunc (Kbar k)) (familyCover k g)]
    (ρ : Fin m → Fin n → familyCover k g)
    (hρ : ∀ i, (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) = ∏ a, (X - C (ρ i a)))
    (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))
    (ψ : familyCover k g →ₐ[Kbar k] familyCover k g) (hψi : ψ.toRingHom.IsIntegral)
    (hψ : ∀ x : RatFunc (Kbar k), ψ (algebraMap (RatFunc (Kbar k)) (familyCover k g) x) =
        algebraMap (RatFunc (Kbar k)) (familyCover k g) (frobRat k x))
    (hψρ : ∀ i a, ψ (ρ i a) = ρ i a ^ Fintype.card k) :
    Fintype.card (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) * goodCount g ≤ classCount ρ ψ hψi ∧
    classCount ρ ψ hψi ≤
      Fintype.card (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) * (goodCount g + badCount g + 1) := by
  classical
  let : MulAction (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g)
      (Place (Kbar k) (familyCover k g)) := galPlaceAction
  -- the fixed points of `t ↦ t^Q` on the line: `Q + 1` of them
  have hQ1 : 1 < Fintype.card k := Fintype.one_lt_card
  have hQK : ((Fintype.card k : ℕ) : Kbar k) = 0 := by
    rw [← map_natCast (algebraMap k (Kbar k)), FiniteField.cast_card_eq_zero, map_zero]
  obtain ⟨hfin, hcardFix⟩ :=
    RationalFunctionField.finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow (Kbar k)
      (Fintype.card k) hQ1 hQK (frobRat k) frobRat_isIntegral (frobRat_X k)
  set Fixf := hfin.toFinset with hFixf
  have hmemFix : ∀ P, P ∈ Fixf ↔ P.restrictAlong (frobRat k) frobRat_isIntegral = P := fun P => by
    rw [Set.Finite.mem_toFinset, Function.mem_fixedPoints_iff]
  -- a twisted fixed place lies over a fixed point
  have hbase : ∀ (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) (W : Place (Kbar k) (familyCover k g)),
      W.restrictAlong ψ hψi = τ • W → W.restrict (RatFunc (Kbar k)) ∈ Fixf := by
    intro τ W h
    rw [hmemFix, ← restrict_restrictAlong (frobRat k) frobRat_isIntegral ψ hψi hψ, h, restrict_gal_smul]
  set X := Fixf.biUnion fun P => P.fiberOver (familyCover k g) with hX
  have hmemX : ∀ W, W ∈ X ↔ W.restrict (RatFunc (Kbar k)) ∈ Fixf := by
    intro W
    simp only [hX, Finset.mem_biUnion, Place.mem_fiberOver]
    exact ⟨fun ⟨P, hP, h⟩ => h ▸ hP, fun h => ⟨_, h, rfl⟩⟩
  -- the class count, place by place
  set hC : Place (Kbar k) (familyCover k g) → ℕ := fun W =>
    (Finset.univ.filter fun τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g =>
      τ ∈ cycleClass ρ ∧ W.restrictAlong ψ hψi = τ • W).card with hhC
  set eW : Place (Kbar k) (familyCover k g) → ℕ := fun W =>
    (Finset.univ.filter fun τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g =>
      W.restrictAlong ψ hψi = τ • W).card with heW
  set f : Place (Kbar k) (RatFunc (Kbar k)) → ℕ := fun P =>
    ∑ W ∈ P.fiberOver (familyCover k g), hC W with hf
  have hclass : classCount ρ ψ hψi = ∑ P ∈ Fixf, f P := by
    unfold classCount
    calc _ = ∑ τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g, ∑ W ∈ X,
          (if (τ ∈ cycleClass ρ ∧ W.restrictAlong ψ hψi = τ • W) then 1 else 0) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hS : {W : Place (Kbar k) (familyCover k g) | W.restrictAlong ψ hψi =
              SemilinearAut.ofAlgAut (τ.restrictScalars (Kbar k)) • W} =
              ((X.filter fun W => W.restrictAlong ψ hψi = τ • W : Finset _) : Set _) := by
            ext W
            simp only [Set.mem_ofPred_eq, Finset.coe_filter]
            exact ⟨fun h => ⟨(hmemX W).mpr (hbase τ W h), h⟩, fun h => h.2⟩
          split_ifs with hτ
          · unfold twistedCount
            rw [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_filter]
            refine Finset.sum_congr rfl fun W _ => ?_
            by_cases hW : W.restrictAlong ψ hψi = τ • W
            · rw [if_pos hW, if_pos ⟨hτ, hW⟩]
            · rw [if_neg hW, if_neg fun h => hW h.2]
          · refine (Finset.sum_eq_zero fun W _ => ?_).symm
            rw [if_neg fun h => hτ h.1]
      _ = ∑ W ∈ X, hC W := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [hhC]
          dsimp only
          rw [Finset.card_filter]
      _ = ∑ P ∈ Fixf, f P := by
          rw [hX, Finset.sum_biUnion]
          intro P _ P' _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro W hW hW'
          exact hne (((Place.mem_fiberOver P).mp hW).symm.trans ((Place.mem_fiberOver P').mp hW'))
  -- over a fixed point, `Σ_{W | P} #{τ : ψ^*W = τW} = |G|`
  have hE : ∀ P ∈ Fixf, ∑ W ∈ P.fiberOver (familyCover k g), eW W =
      Fintype.card (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) := by
    intro P hP
    rw [← Nat.card_eq_fintype_card, ← sum_fiberOver_card_stabilizer P]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hWP : W.restrict (RatFunc (Kbar k)) = P := (Place.mem_fiberOver P).mp hW
    have hV : (W.restrictAlong ψ hψi).restrict (RatFunc (Kbar k)) = W.restrict (RatFunc (Kbar k)) := by
      rw [restrict_restrictAlong (frobRat k) frobRat_isIntegral ψ hψi hψ, hWP, (hmemFix P).mp hP]
    obtain ⟨σ, hσ⟩ := Place.exists_algEquiv_smul_eq_of_restrict_eq W _ hV
    rw [heW]
    simp only
    rw [← hσ]
    show (Finset.univ.filter fun τ => σ • W = τ • W).card = _
    convert card_filter_smul_eq W σ
  have hle : ∀ W, hC W ≤ eW W := by
    intro W
    rw [hhC, heW]
    exact Finset.card_le_card fun τ hτ => by
      rw [Finset.mem_filter] at hτ ⊢
      exact ⟨hτ.1, hτ.2.2⟩
  have hfle : ∀ P ∈ Fixf, f P ≤ Fintype.card (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) :=
    fun P hP => (Finset.sum_le_sum fun W _ => hle W).trans (hE P hP).le
  -- the points `t = c`, `c ∈ k`
  set Pt : k → Place (Kbar k) (RatFunc (Kbar k)) := fun c =>
    RationalFunctionField.placeOfPoint (Kbar k) (algebraMap k (Kbar k) c) with hPt
  have hPtinj : Function.Injective Pt := fun c c' h =>
    (algebraMap k (Kbar k)).injective (RationalFunctionField.placeOfPoint_injective (Kbar k) h)
  have hPtfix : ∀ c, Pt c ∈ Fixf := by
    intro c
    rw [hmemFix, hPt]
    simp only
    rw [P2MW.S_AlgebraicCurve_RationalFunctionField_finite_fixedPoints_restrictAlong_and_natCard_eq_of_map_X_eq_X_pow.AlgebraicCurve.RatFuncFrobFix.restrictAlong_placeOfPoint
      (Fintype.card k) (frobRat k) frobRat_isIntegral (frobRat_X k) Fintype.card_pos, ← map_pow,
      FiniteField.pow_card]
  -- a good point gives `|G|`, a separable point that is not good gives `0`
  have hgood : ∀ c, (∀ i, Irreducible (g i + C c)) →
      f (Pt c) = Fintype.card (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) := by
    intro c hc
    rw [← hE _ (hPtfix c), hf]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hWP := (Place.mem_fiberOver _).mp hW
    rw [hhC, heW]
    exact congrArg Finset.card (Finset.filter_congr fun τ _ =>
      ⟨fun h => h.2, fun h => ⟨mem_cycleClass_of_irreducible hn hg ρ hρ hρinj ψ hψi hψρ c hc W hWP τ h, h⟩⟩)
  have hzero : ∀ c, (∏ i, (g i + C c)).Separable → ¬ (∀ i, Irreducible (g i + C c)) → f (Pt c) = 0 := by
    intro c hsep hng
    rw [hf]
    refine Finset.sum_eq_zero fun W hW => ?_
    have hWP := (Place.mem_fiberOver _).mp hW
    rw [hhC]
    simp only
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro τ - ⟨hτC, hτ⟩
    exact hng (irreducible_of_mem_cycleClass hn hg ρ hρ hρinj ψ hψi hψρ c hsep W hWP τ hτ hτC)
  -- split the fixed points: the `Q` points `t = c` and one more
  have himgsub : Finset.univ.image Pt ⊆ Fixf := fun P hP => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hP
    exact hPtfix c
  have hsplit : ∑ P ∈ Fixf, f P = ∑ P ∈ Fixf \ Finset.univ.image Pt, f P + ∑ c, f (Pt c) := by
    rw [← Finset.sum_sdiff himgsub, Finset.sum_image fun c _ c' _ h => hPtinj h]
  have hrest : (Fixf \ Finset.univ.image Pt).card = 1 := by
    have hF : Fixf.card = Fintype.card k + 1 := by
      rw [← hcardFix, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    have hI : (Finset.univ.image Pt).card = Fintype.card k := by
      rw [Finset.card_image_of_injective _ hPtinj, Finset.card_univ]
    have h := Finset.card_sdiff_add_card_eq_card himgsub
    omega
  rw [hclass, hsplit]
  constructor
  · have h1 : Fintype.card (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) * goodCount g ≤
        ∑ c, f (Pt c) := by
      unfold goodCount
      rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun c _ => ?_
      split_ifs with hc
      · rw [mul_one, hgood c hc]
      · exact Nat.zero_le _
    exact h1.trans (Nat.le_add_left _ _)
  · have h1 : ∑ P ∈ Fixf \ Finset.univ.image Pt, f P ≤
        Fintype.card (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) := by
      calc _ ≤ ∑ P ∈ Fixf \ Finset.univ.image Pt,
            Fintype.card (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) :=
            Finset.sum_le_sum fun P hP => hfle P (Finset.mem_sdiff.mp hP).1
        _ = _ := by rw [Finset.sum_const, hrest, one_smul]
    have h2 : ∑ c, f (Pt c) ≤
        Fintype.card (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) * (goodCount g + badCount g) := by
      unfold goodCount badCount
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hc : ∀ i, Irreducible (g i + C c)
      · rw [if_pos hc, hgood c hc]
        exact Nat.le_mul_of_pos_right _ (by omega)
      · by_cases hs : (∏ i, (g i + C c)).Separable
        · rw [hzero c hs hc]
          exact Nat.zero_le _
        · rw [if_neg hc, if_pos hs, zero_add, mul_one]
          exact hfle _ (hPtfix c)
    rw [mul_add_one]
    omega

end RH.PrimeTuples

#print axioms RH.PrimeTuples.frobenius_class_count
