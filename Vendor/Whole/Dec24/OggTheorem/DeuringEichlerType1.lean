import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerRoot
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerTwo
import Vendor.Whole.Dec15.CdData.ClassFinite

/-!
# The classes of type `ℤ[√−p]` are at most three times the stable classes

Let `B = ℍ[ℚ, a, b]` be definite and ramified exactly at an odd prime `p`, `Λ` a maximal order, `ω ∈ B` with `ω² = −p`
(`Root`) and `p ≡ 3 mod 4`, so that `Θ = (1 + ω)/2`.

* `ncard_twoNbrs_le`: for a right ideal `J = B ∩ yΛ̂`, the right ideals `L = B ∩ zΛ̂` with `2J ⊊ L ⊊ J` are at most three.
  At the place `2`, `Λ₂ ≅ M₂(ℤ₂)` and `L₂ = y₂ G M₂(ℤ₂)` with `G` one of the three lattices of `classify_two`; at every
  other place `L_w = J_w`.
* `exists_twoNbr`: a right ideal `I` stable under `ω` and not under `Θ` lies strictly between `2J` and `J = I + ΘI`, and
  `J` is a stable right ideal.
* `ncard_type1Classes_le_stable`: the classes of type 1 number at most three times the stable classes: `[I] ↦ [I + ΘI]`
  has fibres of at most three classes, each represented by a right ideal strictly between `2J` and a fixed `J`.
* `ncard_type1Classes_le`: the classes of type 1 are at most `3 h(ℚ(√−p))` (`ncard_stableClasses_le`).

On the proof path: with `ncard_stableClasses_le` this bounds the `𝔽_p`-rational supersingular `j` by `4 h(ℚ(√−p))` when
`p ≡ 3 mod 4` (`ncard_fixed_le`, `DeuringEichler.lean`).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Rat.HeightOneSpectrum
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.OggTheorem

variable {a b : ℚ}

/-! ## The place `2` and the unit `2` -/

section Two

theorem exists_resChar_two : ∃ w : HeightOneSpectrum (𝓞 ℚ), resChar w = 2 := by
  obtain ⟨w, hw⟩ := (primesEquiv (R := 𝓞 ℚ)).surjective ⟨2, Nat.prime_two⟩
  exact ⟨w, congrArg Subtype.val hw⟩

/-- The place `2` of `ℚ`. -/
noncomputable def placeTwo : HeightOneSpectrum (𝓞 ℚ) := Classical.choose exists_resChar_two

theorem resChar_placeTwo : resChar placeTwo = 2 := Classical.choose_spec exists_resChar_two

theorem resChar_ne_two {w : HeightOneSpectrum (𝓞 ℚ)} (hw : w ≠ placeTwo) : resChar w ≠ 2 := by
  intro h
  apply hw
  apply (primesEquiv (R := 𝓞 ℚ)).injective
  apply Subtype.ext
  exact h.trans resChar_placeTwo.symm

/-- Away from `2`, `1/2` is integral. -/
theorem two_inv_mem_of_ne {w : HeightOneSpectrum (𝓞 ℚ)} (hw : w ≠ placeTwo) :
    (2 : w.adicCompletion ℚ)⁻¹ ∈ w.adicCompletionIntegers ℚ := by
  have h := (valuation_natCast_eq_one_iff w 2).2 fun hd =>
    resChar_ne_two hw ((Nat.prime_dvd_prime_iff_eq (primesEquiv w).2 Nat.prime_two).1 hd)
  rw [Nat.cast_ofNat] at h
  exact inv_mem_of_valuation_eq_one _ h

/-- The unit `2` of `B`. -/
noncomputable def twoU : (ℍ[ℚ, a, b])ˣ :=
  Units.map (algebraMap ℚ ℍ[ℚ, a, b]).toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero)

theorem coe_twoU : ((twoU : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = algebraMap ℚ ℍ[ℚ, a, b] 2 := rfl

theorem coe_twoU_inv :
    (((twoU : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = algebraMap ℚ ℍ[ℚ, a, b] 2⁻¹ := by
  simp [twoU]

theorem coe_twoU_eq : ((twoU : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = 2 := by
  rw [coe_twoU, map_ofNat]

/-- `2` is central among the units. -/
theorem twoU_mul_comm (β : (ℍ[ℚ, a, b])ˣ) : twoU * β = β * twoU := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_twoU_eq, two_mul, mul_two]

/-- The idele `2`. -/
noncomputable def twoIdele : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ :=
  Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] twoU

theorem coe_unitAt_diag (w : HeightOneSpectrum (𝓞 ℚ)) (u : (ℍ[ℚ, a, b])ˣ) :
    ((unitAt w (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] u) : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) :
      ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = (u : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) := by
  rw [coe_unitAt]
  exact finiteAdeleEvalAt_tmul_one w (u : ℍ[ℚ, a, b])

theorem algebraMap_tmul_one (w : HeightOneSpectrum (𝓞 ℚ)) (q : ℚ) :
    (algebraMap ℚ ℍ[ℚ, a, b] q) ⊗ₜ[ℚ] (1 : w.adicCompletion ℚ) =
      (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (algebraMap ℚ (w.adicCompletion ℚ) q) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem coe_unitAt_twoIdele (w : HeightOneSpectrum (𝓞 ℚ)) :
    ((unitAt w (twoIdele (a := a) (b := b)) : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) :
      ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : w.adicCompletion ℚ) := by
  rw [twoIdele, coe_unitAt_diag, coe_twoU, algebraMap_tmul_one, map_ofNat]

theorem coe_inv_unitAt_twoIdele (w : HeightOneSpectrum (𝓞 ℚ)) :
    (((unitAt w (twoIdele (a := a) (b := b)))⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) :
      ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) = (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : w.adicCompletion ℚ)⁻¹ := by
  rw [← unitAt_inv, twoIdele, ← map_inv, coe_unitAt_diag, coe_twoU_inv, algebraMap_tmul_one, map_inv₀, map_ofNat]

theorem coe_unitAt_twoIdele_mul (w : HeightOneSpectrum (𝓞 ℚ)) (y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ((unitAt w (twoIdele * y) : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
      ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : w.adicCompletion ℚ)) *
        ((unitAt w y : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) := by
  rw [unitAt_mul, Units.val_mul, coe_unitAt_twoIdele]

theorem coe_inv_unitAt_twoIdele_mul (w : HeightOneSpectrum (𝓞 ℚ))
    (y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    (((unitAt w (twoIdele * y))⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) =
      (((unitAt w y)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) *
        ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : w.adicCompletion ℚ)⁻¹) := by
  rw [unitAt_mul, _root_.mul_inv_rev, Units.val_mul, coe_inv_unitAt_twoIdele]

theorem one_tmul_mul_one_tmul (w : HeightOneSpectrum (𝓞 ℚ)) (c c' : w.adicCompletion ℚ) :
    ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c') = (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (c * c') := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- `t (1 ⊗ 2) (1 ⊗ 2⁻¹) = t`. -/
theorem mul_two_mul_two_inv (w : HeightOneSpectrum (𝓞 ℚ)) (t : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) :
    t * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : w.adicCompletion ℚ)) * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : w.adicCompletion ℚ)⁻¹) = t := by
  haveI : CharZero (w.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (w.adicCompletion ℚ)).injective
  have h2 : (2 : w.adicCompletion ℚ) ≠ 0 := two_ne_zero
  rw [mul_assoc, one_tmul_mul_one_tmul, mul_inv_cancel₀ h2, ← Algebra.TensorProduct.one_def, mul_one]

/-- A pointwise translate by a unit is an order embedding. -/
theorem unit_smul_le_iff (β : (ℍ[ℚ, a, b])ˣ) {L L' : Submodule ℤ ℍ[ℚ, a, b]} : β • L ≤ β • L' ↔ L ≤ L' := by
  constructor
  · intro h z hz
    obtain ⟨u, hu, hzu⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
      (h (Submodule.smul_mem_pointwise_smul z β L hz))
    rwa [← (smul_left_cancel_iff β).1 hzu]
  · intro h z hz
    obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    exact Submodule.smul_mem_pointwise_smul u β L' (h hu)

theorem unit_smul_inj (β : (ℍ[ℚ, a, b])ˣ) {L L' : Submodule ℤ ℍ[ℚ, a, b]} : β • L = β • L' ↔ L = L' :=
  ⟨fun h => le_antisymm ((unit_smul_le_iff β).1 h.le) ((unit_smul_le_iff β).1 h.ge), fun h => h ▸ rfl⟩

end Two

/-! ## The right ideals between `2J` and `J` -/

section Nbrs

/-- The right ideals `L = B ∩ zΛ̂` with `2J ⊊ L ⊊ J`, `J = B ∩ yΛ̂`. -/
def TwoNbrs (Λ : Submodule ℤ ℍ[ℚ, a, b]) (y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    Set (Submodule ℤ ℍ[ℚ, a, b]) :=
  {L | ∃ z, L = Submodule.ofFiniteIdele Λ z ∧ L ≤ Submodule.ofFiniteIdele Λ y ∧
    Submodule.ofFiniteIdele Λ (twoIdele * y) ≤ L ∧ L ≠ Submodule.ofFiniteIdele Λ y ∧
    L ≠ Submodule.ofFiniteIdele Λ (twoIdele * y)}

variable {Λ : Submodule ℤ ℍ[ℚ, a, b]}

/-- Away from `2`, a right ideal between `2J` and `J` agrees with `J`. -/
theorem localBox_iff_of_ne (hΛ : IsOrder Λ) (y z : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hle : Submodule.ofFiniteIdele Λ z ≤ Submodule.ofFiniteIdele Λ y)
    (h2 : Submodule.ofFiniteIdele Λ (twoIdele * y) ≤ Submodule.ofFiniteIdele Λ z)
    {w : HeightOneSpectrum (𝓞 ℚ)} (hw : w ≠ placeTwo) (t : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ) :
    t ∈ Submodule.localBox (Submodule.ofFiniteIdele Λ z) w ↔
      t ∈ Submodule.localBox (Submodule.ofFiniteIdele Λ y) w := by
  refine ⟨fun ht => localBox_mono' w hle ht, fun ht => ?_⟩
  rw [mem_localBox_ofFiniteIdele hΛ] at ht ⊢
  have h1 := inv_mul_mem_localBox_of_le hΛ z (twoIdele * y) h2 w
  rw [coe_unitAt_twoIdele_mul] at h1
  have h3 := RH.FLTLaws.localBox_mul_mem (fun _ hx _ hy => hΛ.mul_mem hx hy) h1 ht
  have h4 := mul_one_tmul_mem_localBox Λ w h3 (two_inv_mem_of_ne hw)
  rwa [mul_assoc (((unitAt w z)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ),
    mul_assoc ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : w.adicCompletion ℚ)), Units.mul_inv_cancel_left, ← one_tmul_comm,
    ← mul_assoc, mul_two_mul_two_inv] at h4

/-- **Translating a neighbour**: if `L ∈ TwoNbrs y` then `βL ∈ TwoNbrs (β y u)` for `β ∈ B^×` and `u ∈ Λ̂^×`. -/
theorem diag_mem_twoNbrs (hΛ : IsOrder Λ) (x y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (h : Submodule.ofFiniteIdele Λ x ∈ TwoNbrs Λ y) (β : (ℍ[ℚ, a, b])ˣ)
    (u : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (hu : u ∈ Submodule.finiteIdeleStabilizer Λ) :
    Submodule.ofFiniteIdele Λ (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * x) ∈
      TwoNbrs Λ (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * y * u) := by
  obtain ⟨-, -, hle, h2le, hne, hne2⟩ := h
  have hstab : ∀ g : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      Submodule.ofFiniteIdele Λ (g * u) = Submodule.ofFiniteIdele Λ g := fun g =>
    ((Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff Λ hΛ.fg hΛ.spanTop _ _).2
      (by rw [inv_mul_cancel_left]; exact hu)).symm
  have hyu : Submodule.ofFiniteIdele Λ (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * y * u) =
      β • Submodule.ofFiniteIdele Λ y := by
    rw [hstab, Submodule.ofFiniteIdele_diagonal_mul]
  have hc : twoIdele * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β = Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * twoIdele := by
    rw [twoIdele, ← map_mul, ← map_mul, twoU_mul_comm]
  have h2yu : Submodule.ofFiniteIdele Λ (twoIdele * (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * y * u)) =
      β • Submodule.ofFiniteIdele Λ (twoIdele * y) := by
    have : twoIdele * (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * y * u) =
        Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * (twoIdele * y) * u := by
      rw [← mul_assoc, ← mul_assoc, hc, mul_assoc _ twoIdele y]
    rw [this, hstab, Submodule.ofFiniteIdele_diagonal_mul]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> rw [Submodule.ofFiniteIdele_diagonal_mul]
  · rw [hyu]; exact (unit_smul_le_iff β).2 hle
  · rw [h2yu]; exact (unit_smul_le_iff β).2 h2le
  · rw [hyu]; exact (unit_smul_inj β).not.2 hne
  · rw [h2yu]; exact (unit_smul_inj β).not.2 hne2

variable {p : ℕ} [hpf : Fact p.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b p) (hΛ : IsMaximalOrder Λ)

include hdef hΛ in
/-- **The right ideals strictly between `2J` and `J` are at most three.** -/
theorem ncard_twoNbrs_le (hp2 : p ≠ 2) (y : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    (TwoNbrs Λ y).Finite ∧ (TwoNbrs Λ y).ncard ≤ 3 := by
  classical
  have hΛo := hΛ.isOrder
  set w := placeTwo with hw
  set F := w.adicCompletion ℚ
  set O := w.adicCompletionIntegers ℚ
  have hpw : (p : 𝓞 ℚ) ∉ w.asIdeal := fun h => by
    have hd := (natCast_mem_asIdeal_iff w p).1 h
    have hd' : 2 ∣ p := by rw [← resChar_placeTwo]; exact hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpf.out).1 hd').symm
  have h1w : ((1 : ℕ) : 𝓞 ℚ) ∉ w.asIdeal := by
    rw [Nat.cast_one]; exact w.asIdeal.ne_top_iff_one.1 w.isPrime.ne_top
  have hE : IsEichlerOrder Λ 1 := ⟨Λ, Λ, hΛ, hΛ, inf_idem _ |>.symm, AddSubgroup.relIndex_self _⟩
  obtain ⟨φ, hφ1, hφΛ⟩ := IsEichlerOrder.exists_ringEquiv_mem_localBox_iff_of_notMem hdef hE w hpw h1w
  -- the valuation at `2`
  have hres2 : resChar w = 2 := resChar_placeTwo
  have h2 : O.valuation (2 : F) < 1 := by
    have := (valuation_intCast_lt_one_iff w 2).2 (by rw [hres2]; norm_num)
    simpa using this
  have hres : ∀ x ∈ O, O.valuation x < 1 ∨ O.valuation (x - 1) < 1 :=
    fun x hx => valuation_lt_one_or_sub_one_lt_one w hres2 hx
  have hdiv : ∀ x ∈ O, O.valuation x < 1 → x / 2 ∈ O := by
    intro x _ hx
    have := div_mem_of_valuation_lt_one w hx
    rwa [hres2, Nat.cast_ofNat] at this
  set Y : ℍ[ℚ, a, b] ⊗[ℚ] F := ((unitAt w y : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F) with hY
  set Yi : ℍ[ℚ, a, b] ⊗[ℚ] F := (((unitAt w y)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F) with hYi
  let Lat : F → F → Set ℍ[ℚ, a, b] := fun c₀ c₁ =>
    {e | e ∈ Submodule.ofFiniteIdele Λ y ∧ RowCond O c₀ c₁ (φ (Yi * (e ⊗ₜ[ℚ] (1 : F))))}
  have hφc : ∀ c : F, φ ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] c) = c • (1 : Matrix (Fin 2) (Fin 2) F) := hφ1
  have key : ∀ L ∈ TwoNbrs Λ y, ∃ c₀ c₁ : F, ((c₀ = 0 ∧ c₁ = 1) ∨ (c₀ = 1 ∧ c₁ = 0) ∨ (c₀ = 1 ∧ c₁ = -1)) ∧
      (L : Set ℍ[ℚ, a, b]) = Lat c₀ c₁ := by
    rintro L ⟨z, rfl, hle, h2le, hne, hne2⟩
    set Z : ℍ[ℚ, a, b] ⊗[ℚ] F := ((unitAt w z : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F) with hZ
    set Zi : ℍ[ℚ, a, b] ⊗[ℚ] F := (((unitAt w z)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] F)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] F) with hZi
    set G := φ (Yi * Z) with hG
    set Gi := φ (Zi * Y) with hGi
    have hGG : G * Gi = 1 := by
      rw [hG, hGi, ← map_mul, mul_assoc, hZ, hZi, Units.mul_inv_cancel_left, hY, hYi, Units.inv_mul, map_one]
    have hGG' : Gi * G = 1 := by
      rw [hG, hGi, ← map_mul, mul_assoc, hZ, hZi, hY, hYi, Units.mul_inv_cancel_left, Units.inv_mul, map_one]
    have hGint : IsIntMat O G := (hφΛ _).1 (inv_mul_mem_localBox_of_le hΛo y z hle w)
    have h2G : IsIntMat O ((2 : F) • Gi) := by
      have h : Zi * (((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : F)) * Y) ∈ Submodule.localBox Λ w := by
        have h0 := inv_mul_mem_localBox_of_le hΛo z (twoIdele * y) h2le w
        rwa [coe_unitAt_twoIdele_mul] at h0
      have h' : Zi * Y * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : F)) ∈ Submodule.localBox Λ w := by
        rwa [mul_assoc, one_tmul_comm]
      have h'' := (hφΛ _).1 h'
      rwa [map_mul, hφc, Matrix.mul_smul, Matrix.mul_one] at h''
    -- away from `2` the inclusions `2J ⊆ L ⊆ J` give `z_w⁻¹ y_w ∈ Λ_w` and `(1/2) y_w⁻¹ z_w ∈ Λ_w`
    have hoff : ∀ w' : HeightOneSpectrum (𝓞 ℚ), w' ≠ placeTwo →
        (((unitAt w' z)⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ) *
          ((unitAt w' y : (ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] w'.adicCompletion ℚ) ∈
          Submodule.localBox Λ w' := by
      intro w' hw2
      have h1 := inv_mul_mem_localBox_of_le hΛo z (twoIdele * y) h2le w'
      rw [coe_unitAt_twoIdele_mul, ← one_tmul_comm, ← mul_assoc] at h1
      have h4 := mul_one_tmul_mem_localBox Λ w' h1 (two_inv_mem_of_ne hw2)
      rwa [mul_two_mul_two_inv] at h4
    have hGin : ¬ IsIntMat O Gi := by
      intro hint
      obtain ⟨w', hw'⟩ := exists_place_of_lt hΛo y z hne hle
      by_cases hw2 : w' = placeTwo
      · subst hw2
        exact hw' ((hφΛ _).2 hint)
      · exact hw' (hoff w' hw2)
    have hG2 : ¬ IsIntMat O ((2 : F)⁻¹ • G) := by
      intro hint
      obtain ⟨w', hw'⟩ := exists_place_of_lt hΛo z (twoIdele * y) (Ne.symm hne2) h2le
      rw [coe_inv_unitAt_twoIdele_mul, mul_assoc, ← one_tmul_comm, ← mul_assoc] at hw'
      by_cases hw2 : w' = placeTwo
      · subst hw2
        apply hw'
        apply (hφΛ _).2
        have : φ (Yi * Z * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : F)⁻¹)) = (2 : F)⁻¹ • G := by
          rw [map_mul, hφc, Matrix.mul_smul, Matrix.mul_one]
        have hint' : IsIntMat O (φ (Yi * Z * ((1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (2 : F)⁻¹))) := by rw [this]; exact hint
        exact hint'
      · apply hw'
        exact mul_one_tmul_mem_localBox Λ w' (inv_mul_mem_localBox_of_le hΛo y z hle w') (two_inv_mem_of_ne hw2)
    obtain ⟨c₀, c₁, hc, hcl⟩ := classify_two O h2 hres hdiv G Gi hGG hGG' hGint h2G hGin hG2
    refine ⟨c₀, c₁, hc, ?_⟩
    have hφe : ∀ e : ℍ[ℚ, a, b], φ (Zi * (e ⊗ₜ[ℚ] (1 : F))) = Gi * φ (Yi * (e ⊗ₜ[ℚ] (1 : F))) := by
      intro e
      rw [hGi, ← map_mul, mul_assoc, hY, hYi, Units.mul_inv_cancel_left]
    ext e
    simp only [SetLike.mem_coe, Lat, Set.mem_ofPred_eq]
    rw [mem_ofFiniteIdele_iff_localBox hΛo z e, mem_ofFiniteIdele_iff_localBox hΛo y e]
    constructor
    · intro he
      refine ⟨fun w' => localBox_mono' w' hle (he w'), ?_⟩
      have h : Zi * (e ⊗ₜ[ℚ] (1 : F)) ∈ Submodule.localBox Λ w :=
        (mem_localBox_ofFiniteIdele hΛo z w _).1 (he w)
      have h' := (hφΛ _).1 h
      rw [hφe] at h'
      exact ((hcl _).1 h').2
    · rintro ⟨he, hrow⟩ w'
      by_cases hw2 : w' = placeTwo
      · subst hw2
        have hJ2 : Yi * (e ⊗ₜ[ℚ] (1 : F)) ∈ Submodule.localBox Λ w :=
          (mem_localBox_ofFiniteIdele hΛo y w _).1 (he w)
        have hint := (hcl _).2 ⟨(hφΛ _).1 hJ2, hrow⟩
        rw [← hφe] at hint
        exact (mem_localBox_ofFiniteIdele hΛo z w _).2 ((hφΛ _).2 hint)
      · exact (localBox_iff_of_ne hΛo y z hle h2le hw2 _).2 (he w')
  have hsub : (SetLike.coe '' TwoNbrs Λ y) ⊆ ({Lat 0 1, Lat 1 0, Lat 1 (-1)} : Set (Set ℍ[ℚ, a, b])) := by
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨c₀, c₁, hc, hLc⟩ := key L hL
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hLc
    · exact Or.inr (Or.inl hLc)
    · exact Or.inr (Or.inr hLc)
  refine ⟨Set.Finite.of_finite_image ((Set.toFinite _).subset hsub) SetLike.coe_injective.injOn, ?_⟩
  calc (TwoNbrs Λ y).ncard = (SetLike.coe '' TwoNbrs Λ y).ncard :=
        (Set.ncard_image_of_injective _ SetLike.coe_injective).symm
    _ ≤ ({Lat 0 1, Lat 1 0, Lat 1 (-1)} : Set (Set ℍ[ℚ, a, b])).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ 3 := by
      refine (Set.ncard_insert_le _ _).trans ?_
      have := Set.ncard_insert_le (Lat 1 0) {Lat 1 (-1)}
      rw [Set.ncard_singleton] at this
      omega

end Nbrs

/-! ## From a right ideal of type 1 to a stable right ideal -/

section Type1

variable {p : ℕ} [hpf : Fact p.Prime] [hp4 : Fact (p % 4 = 1 ∨ p % 4 = 3)]
variable {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hdef : IsDefiniteRamifiedExactlyAt a b p) (hΛ : IsMaximalOrder Λ)

/-- The unit `1/2` of `B`. -/
noncomputable def halfU : (ℍ[ℚ, a, b])ˣ :=
  Units.map (algebraMap ℚ ℍ[ℚ, a, b]).toMonoidHom (Units.mk0 (1 / 2 : ℚ) (by norm_num))

theorem halfU_smul (z : ℍ[ℚ, a, b]) : (halfU : (ℍ[ℚ, a, b])ˣ) • z = (1 / 2 : ℚ) • z := by
  rw [Units.smul_def, smul_eq_mul]
  show algebraMap ℚ ℍ[ℚ, a, b] (1 / 2) * z = _
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem twoU_smul (z : ℍ[ℚ, a, b]) : (twoU : (ℍ[ℚ, a, b])ˣ) • z = 2 * z := by
  rw [Units.smul_def, smul_eq_mul, coe_twoU_eq]

namespace Root

variable (R : Root a b p)

theorem theta_eq_of_three (h3 : p % 4 = 3) : R.theta = (1 / 2 : ℚ) • (1 + R.root) := by
  simp [theta, h3]

theorem two_mul_theta (h3 : p % 4 = 3) (z : ℍ[ℚ, a, b]) : 2 * (R.theta * z) = z + R.root * z := by
  rw [R.theta_eq_of_three h3, smul_mul_assoc, mul_smul_comm, two_mul, smul_add, ← add_smul]
  norm_num [add_mul]

include hdef hΛ in
/-- **A right ideal of type 1 lies strictly between `2J` and the stable right ideal `J = I + ΘI`.** -/
theorem exists_twoNbr (h3 : p % 4 = 3) (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hω : ∀ z ∈ Submodule.ofFiniteIdele Λ x, R.root * z ∈ Submodule.ofFiniteIdele Λ x)
    (hns : ¬ R.IsStable (Submodule.ofFiniteIdele Λ x)) :
    ∃ y, R.IsStable (Submodule.ofFiniteIdele Λ y) ∧ Submodule.ofFiniteIdele Λ x ∈ TwoNbrs Λ y := by
  have hΛo := hΛ.isOrder
  set I := Submodule.ofFiniteIdele Λ x with hI
  set J₀ : Submodule ℤ ℍ[ℚ, a, b] := I ⊔ I.map (LinearMap.mulLeft ℤ R.theta) with hJ₀
  have hω1 : ∀ z ∈ I, z + R.root * z ∈ I := fun z hz => add_mem hz (hω z hz)
  have hmemJ : ∀ t ∈ J₀, ∃ i ∈ I, ∃ i' ∈ I, t = i + R.theta * i' := by
    intro t ht
    obtain ⟨i, hi, m, hm, rfl⟩ := Submodule.mem_sup.1 ht
    obtain ⟨i', hi', rfl⟩ := Submodule.mem_map.1 hm
    exact ⟨i, hi, i', hi', rfl⟩
  have hthetaJ : ∀ i' ∈ I, R.theta * i' ∈ J₀ :=
    fun i' hi' => Submodule.mem_sup_right (Submodule.mem_map_of_mem hi')
  -- `J₀ ≤ ½ I`
  have hJle : J₀ ≤ Submodule.ofFiniteIdele Λ (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] halfU * x) := by
    rw [Submodule.ofFiniteIdele_diagonal_mul]
    intro t ht
    obtain ⟨i, hi, i', hi', rfl⟩ := hmemJ t ht
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨2 * i + (i' + R.root * i'), add_mem ?_ (hω1 i' hi'), ?_⟩
    · rw [two_mul]; exact add_mem hi hi
    · rw [halfU_smul, smul_add, ← R.two_mul_theta h3, ← smul_mul_assoc, ← smul_mul_assoc,
        show (1 / 2 : ℚ) • (2 : ℍ[ℚ, a, b]) = 1 by
          rw [show (2 : ℍ[ℚ, a, b]) = (2 : ℚ) • (1 : ℍ[ℚ, a, b]) by rw [two_smul, one_add_one_eq_two], smul_smul]
          norm_num,
        one_mul, one_mul]
  have hJmul : ∀ k ∈ J₀, ∀ l ∈ Λ, k * l ∈ J₀ := by
    intro k hk l hl
    obtain ⟨i, hi, i', hi', rfl⟩ := hmemJ k hk
    rw [add_mul, mul_assoc]
    exact add_mem (Submodule.mem_sup_left (ofFiniteIdele_mul_mem hΛo x hi hl))
      (hthetaJ _ (ofFiniteIdele_mul_mem hΛo x hi' hl))
  have hJfull : ∃ n : ℕ, n ≠ 0 ∧ ∀ z ∈ Submodule.ofFiniteIdele Λ
      (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] halfU * x), (n : ℚ) • z ∈ J₀ := by
    refine ⟨2, two_ne_zero, fun z hz => ?_⟩
    rw [Submodule.ofFiniteIdele_diagonal_mul] at hz
    obtain ⟨s, hs, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    have h1 : ((2 : ℕ) : ℚ) * (1 / 2) = 1 := by norm_num
    rw [halfU_smul, smul_smul, h1, one_smul]
    exact Submodule.mem_sup_left hs
  obtain ⟨y, hy⟩ := IsMaximalOrder.exists_eq_ofFiniteIdele_of_forall_mul_mem hpf.out hdef hΛ _ J₀ hJle hJmul hJfull
  -- `J` is stable
  have hqt : (qt p : ℚ) = 1 := by simp [qt, h3]
  have hJs : R.IsStable J₀ := by
    rw [R.isStable_iff_theta]
    intro t ht
    obtain ⟨i, hi, i', hi', rfl⟩ := hmemJ t ht
    have hθθ := R.theta_mul_self hp4.out
    rw [hqt, one_smul] at hθθ
    have : R.theta * (i + R.theta * i') = R.theta * (i + i') + (-(qn p : ℚ)) • i' := by
      rw [mul_add, ← mul_assoc, hθθ, add_mul, smul_mul_assoc, one_mul, mul_add]
      abel
    rw [this]
    refine add_mem (hthetaJ _ (add_mem hi hi')) (Submodule.mem_sup_left ?_)
    rw [show (-(qn p : ℚ)) = (((-(qn p : ℤ)) : ℤ) : ℚ) by push_cast; ring, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ hi'
  have h2J : Submodule.ofFiniteIdele Λ (twoIdele * y) = (twoU : (ℍ[ℚ, a, b])ˣ) • J₀ := by
    rw [twoIdele, Submodule.ofFiniteIdele_diagonal_mul, ← hy]
  refine ⟨y, by rw [← hy]; exact hJs, x, rfl, by rw [← hy]; exact le_sup_left, ?_, ?_, ?_⟩
  · rw [h2J]
    intro t ht
    obtain ⟨s, hs, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ht
    obtain ⟨i, hi, i', hi', rfl⟩ := hmemJ s hs
    rw [twoU_smul, mul_add, R.two_mul_theta h3, two_mul]
    exact add_mem (add_mem hi hi) (hω1 i' hi')
  · intro h
    apply hns
    rw [h, ← hy]
    exact hJs
  · intro h
    apply hns
    rw [h, h2J, R.isStable_iff_theta]
    intro t ht
    obtain ⟨s, hs, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ht
    rw [twoU_smul, two_mul, mul_add, ← two_mul, ← twoU_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ ((R.isStable_iff_theta _).1 hJs s hs)

include hdef hΛ in
/-- **The classes of type 1 are at most three times the stable classes.** -/
theorem ncard_type1Classes_le_stable (h3 : p % 4 = 3) :
    (R.Type1Classes Λ).ncard ≤ 3 * (R.StableClasses Λ).ncard := by
  classical
  have hΛo := hΛ.isOrder
  have hp2 : p ≠ 2 := by omega
  have : Finite (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
    RH.CdData.finite_classSet_of_isOrder hdef.neg_left hdef.neg_right Λ hΛo
  set U := Submodule.finiteIdeleStabilizer Λ with hU
  have hdata : ∀ c ∈ R.Type1Classes Λ, ∃ xy : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ×
      (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, ClassSet.mk U xy.1 = c ∧
      R.IsStable (Submodule.ofFiniteIdele Λ xy.2) ∧ Submodule.ofFiniteIdele Λ xy.1 ∈ TwoNbrs Λ xy.2 := by
    rintro c ⟨x, rfl, hω, hns⟩
    obtain ⟨y, hy, hn⟩ := R.exists_twoNbr hdef hΛ h3 x hω hns
    exact ⟨(x, y), rfl, hy, hn⟩
  choose! XY hXc hYs hXY using hdata
  let g : ClassSet U → ClassSet U := fun c => ClassSet.mk U (XY c).2
  set T := (Set.toFinite (R.Type1Classes Λ)).toFinset with hT
  have himg : T.image g ⊆ (Set.toFinite (R.StableClasses Λ)).toFinset := by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    rw [Set.Finite.mem_toFinset] at hc ⊢
    exact ⟨(XY c).2, rfl, hYs c hc⟩
  have hfib : ∀ s ∈ T.image g, (T.filter fun c => g c = s).card ≤ 3 := by
    intro s hs
    obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.1 hs
    have hrep : ∀ c ∈ T.filter (fun c => g c = g c₀), ∃ z, ClassSet.mk U z = c ∧
        Submodule.ofFiniteIdele Λ z ∈ TwoNbrs Λ (XY c₀).2 := by
      intro c hc
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
      obtain ⟨hcT, hgc⟩ := hc
      change ClassSet.mk U (XY c).2 = ClassSet.mk U (XY c₀).2 at hgc
      obtain ⟨δ, hδ, u, hu, hy⟩ := (DoubleCoset.eq _ _ _ _).1 hgc
      obtain ⟨β, rfl⟩ := MonoidHom.mem_range.1 hδ
      refine ⟨Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * (XY c).1, ?_, ?_⟩
      · rw [ClassSet.mk_diagonal_mul]; exact hXc c hcT
      · rw [hy]; exact diag_mem_twoNbrs hΛo _ _ (hXY c hcT) β u hu
    choose! Z hZc hZn using hrep
    obtain ⟨hfin, hle3⟩ := ncard_twoNbrs_le hdef hΛ hp2 (XY c₀).2
    rw [← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard_of_injOn (fun c => Submodule.ofFiniteIdele Λ (Z c))
      (fun c hc => hZn c hc) ?_ hfin) hle3
    intro c hc c' hc' hcc
    rw [← hZc c hc, ← hZc c' hc']
    have h := (Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff Λ hΛo.fg hΛo.spanTop _ _).1 hcc
    exact (DoubleCoset.eq _ _ _ _).2 ⟨1, one_mem _, _, h, by group⟩
  calc (R.Type1Classes Λ).ncard = T.card := Set.ncard_eq_toFinset_card _ _
    _ ≤ 3 * (T.image g).card := Finset.card_le_mul_card_image T 3 hfib
    _ ≤ 3 * (Set.toFinite (R.StableClasses Λ)).toFinset.card := Nat.mul_le_mul_left 3 (Finset.card_le_card himg)
    _ = 3 * (R.StableClasses Λ).ncard := by rw [← Set.ncard_eq_toFinset_card _ _]

include hdef hΛ in
/-- **The classes of type 1 are at most `3 h(ℚ(√−p))`.** -/
theorem ncard_type1Classes_le (h3 : p % 4 = 3) : (R.Type1Classes Λ).ncard ≤ 3 * classNumber (qfield p) :=
  (R.ncard_type1Classes_le_stable hdef hΛ h3).trans (Nat.mul_le_mul_left 3 (R.ncard_stableClasses_le hdef hΛ))

end Root

end Type1

end RH.OggTheorem
