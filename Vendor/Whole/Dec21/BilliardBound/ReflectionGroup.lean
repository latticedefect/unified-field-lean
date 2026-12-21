import Mathlib
import Vendor.Whole.Dec21.BilliardBound.Table

/-!
# The reflection group of Hartnoll–Yang's table

`GL₂(ℤ)` acts on the upper half plane, a matrix of determinant `−1` through `z ↦ −z̄`. `W` is the group of the maps it
induces, and `χ` is the determinant, a sign on `W`.

* `W_cases`: an element of `W` is an element of `SL₂(ℤ)`, with sign `1`, or one followed by `z ↦ −z̄`, with sign `−1`.
* `tile`: the table, as an open set of `ℍ`. `tile_rigid`: only `±1` moves a point of the tile into the tile.
* `isFundamentalDomain_tile`: the tile is a fundamental domain of `W` for the hyperbolic area.
* `finite_meet`: finitely many elements of `W` move a compact set to meet itself.

On the proof path: odd automorphic functions are the functions `F(g z) = χ(g) F(z)`, and the tile carries them; used in the
existence of waves, `RH.BilliardBound.exists_wave`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane Matrix.SpecialLinearGroup

open scoped MatrixGroups Modular

/-! ## 1. The group and its sign -/

/-- The integer matrices as real ones. -/
noncomputable def toR : GL (Fin 2) ℤ →* GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)

/-- The action of `GL₂(ℤ)` on `ℍ`, as permutations. -/
noncomputable def rho : GL (Fin 2) ℤ →* Equiv.Perm ℍ := (MulAction.toPermHom (GL (Fin 2) ℝ) ℍ).comp toR

theorem rho_apply (A : GL (Fin 2) ℤ) (z : ℍ) : rho A z = toR A • z := rfl

/-- The reflection group of the table: the maps of `ℍ` induced by `GL₂(ℤ)`. -/
noncomputable def W : Subgroup (Equiv.Perm ℍ) := rho.range

theorem W_smul (g : W) (z : ℍ) : g • z = (g : Equiv.Perm ℍ) z := rfl

theorem toR_neg (A : GL (Fin 2) ℤ) : toR (-A) = -toR A := by
  ext i j; simp [toR]

theorem rho_neg (A : GL (Fin 2) ℤ) : rho (-A) = rho A := by
  ext z; rw [rho_apply, rho_apply, toR_neg, neg_smul]

/-- The integer matrix of `z ↦ −z̄`. -/
def JZ : GL (Fin 2) ℤ := ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩

theorem toR_JZ : toR JZ = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toR, JZ]

theorem JZ_sq : JZ * JZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JZ]

/-- An integer matrix of determinant `1` as an element of `SL₂(ℤ)`. -/
def toSL (A : GL (Fin 2) ℤ) (h : A.val.det = 1) : SL(2, ℤ) := ⟨A.val, h⟩

/-- An integer matrix of determinant `1` acts as the element of `SL₂(ℤ)`. -/
theorem rho_of_det_one {A : GL (Fin 2) ℤ} (h : A.val.det = 1) (z : ℍ) : rho A z = toSL A h • z := by
  rw [rho_apply, ModularGroup.sl_moeb]
  congr 1
  ext i j
  simp only [toR, toSL, Matrix.GeneralLinearGroup.map_apply]
  rfl

theorem det_cases (A : GL (Fin 2) ℤ) : A.val.det = 1 ∨ A.val.det = -1 :=
  Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det A.val).1 A.isUnit)

theorem det_JZ_mul (A : GL (Fin 2) ℤ) : (JZ * A).val.det = -A.val.det := by
  rw [Units.val_mul, Matrix.det_mul]
  simp [JZ]

theorem det_JZ_mul' {A : GL (Fin 2) ℤ} (h : A.val.det = -1) : (JZ * A).val.det = 1 := by
  rw [det_JZ_mul, h]; rfl

/-- An element of `GL₂(ℤ)` of determinant `−1` is `z ↦ −z̄` after an element of `SL₂(ℤ)`. -/
theorem rho_of_det_neg {A : GL (Fin 2) ℤ} (h : A.val.det = -1) (z : ℍ) :
    rho A z = J • (toSL (JZ * A) (det_JZ_mul' h) • z) := by
  rw [← rho_of_det_one, rho_apply, rho_apply, map_mul, toR_JZ, mul_smul, smul_smul, ← sq, J_sq, one_smul]

/-! ## 2. The tile -/

/-- The table as an open set of `ℍ`. -/
def tile : Set ℍ := {z | 0 < z.re ∧ z.re < 1 / 2 ∧ 1 < Complex.normSq z}

theorem isOpen_tile : IsOpen tile := by
  have h1 : IsOpen {z : ℍ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {z : ℍ | z.re < 1 / 2} := isOpen_lt continuous_re continuous_const
  have h3 : IsOpen {z : ℍ | 1 < Complex.normSq z} :=
    isOpen_lt continuous_const (Complex.continuous_normSq.comp continuous_coe)
  exact h1.inter (h2.inter h3)

theorem measurableSet_tile : MeasurableSet tile := isOpen_tile.measurableSet

theorem tile_subset_fdo {z : ℍ} (h : z ∈ tile) : z ∈ 𝒟ᵒ := by
  refine ⟨h.2.2, ?_⟩
  rw [abs_lt]
  exact ⟨by linarith [h.1], h.2.1⟩

theorem J_re (z : ℍ) : (J • z).re = -z.re := by
  rw [← coe_re, coe_J_smul]; simp

theorem J_im (z : ℍ) : (J • z).im = z.im := by
  rw [← coe_im, coe_J_smul]; simp

theorem J_normSq (z : ℍ) : Complex.normSq (J • z : ℍ) = Complex.normSq z := by
  rw [coe_J_smul, Complex.normSq_neg, Complex.normSq_conj]

theorem J_tile_fdo {z : ℍ} (h : z ∈ tile) : J • z ∈ 𝒟ᵒ := by
  refine ⟨by rw [J_normSq]; exact h.2.2, ?_⟩
  rw [J_re, abs_neg]
  exact (tile_subset_fdo h).2

/-- **Only `±1` moves a point of the tile into the tile.** -/
theorem tile_rigid {A : GL (Fin 2) ℤ} {z : ℍ} (hz : z ∈ tile) (hA : rho A z ∈ tile) : A = 1 ∨ A = -1 := by
  rcases det_cases A with h | h
  · rw [rho_of_det_one h] at hA
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo (tile_subset_fdo hz) (tile_subset_fdo hA) with e | e
    · left
      ext i j
      exact congrArg (fun g : SL(2, ℤ) => g.1 i j) e
    · right
      ext i j
      exact congrArg (fun g : SL(2, ℤ) => g.1 i j) e
  · exfalso
    rw [rho_of_det_neg h] at hA
    set s : SL(2, ℤ) := toSL (JZ * A) (det_JZ_mul' h)
    have h2 : s • z ∈ 𝒟ᵒ := by
      have := J_tile_fdo hA
      rwa [smul_smul, ← sq, J_sq, one_smul] at this
    have h3 : s • z = z := (ModularGroup.eq_smul_self_of_mem_fdo_mem_fdo (tile_subset_fdo hz) h2).symm
    rw [h3] at hA
    have := hA.1
    rw [J_re] at this
    linarith [hz.1]

theorem exists_tile_point : ∃ z : ℍ, z ∈ tile := by
  refine ⟨⟨1 / 4 + 2 * Complex.I, by simp⟩, ?_, ?_, ?_⟩
  · show (0 : ℝ) < (1 / 4 + 2 * Complex.I : ℂ).re
    norm_num
  · show (1 / 4 + 2 * Complex.I : ℂ).re < 1 / 2
    norm_num
  · show 1 < Complex.normSq (1 / 4 + 2 * Complex.I : ℂ)
    rw [Complex.normSq_apply]
    norm_num

theorem rho_eq_one {A : GL (Fin 2) ℤ} (h : rho A = 1) : A = 1 ∨ A = -1 := by
  obtain ⟨z, hz⟩ := exists_tile_point
  exact tile_rigid hz (by rw [h]; exact hz)

/-- The sign of an element of `W`: the determinant of a matrix that induces it. -/
noncomputable def chi (g : W) : ℝ := ((Classical.choose g.2 : GL (Fin 2) ℤ).val.det : ℤ)

theorem chi_eq {g : W} {A : GL (Fin 2) ℤ} (h : rho A = g) : chi g = (A.val.det : ℤ) := by
  have hc : rho (Classical.choose g.2) = g := Classical.choose_spec g.2
  set B : GL (Fin 2) ℤ := Classical.choose g.2 with hB
  have h1 : rho (A⁻¹ * B) = 1 := by rw [map_mul, map_inv, h, hc, inv_mul_cancel]
  have h2 : B = A ∨ B = -A := by
    rcases rho_eq_one h1 with e | e
    · left; rw [← mul_one A, ← e, mul_inv_cancel_left]
    · right
      have : B = A * (A⁻¹ * B) := by rw [mul_inv_cancel_left]
      rw [this, e, mul_neg, mul_one]
  have h3 : B.val.det = A.val.det := by
    rcases h2 with e | e
    · rw [e]
    · rw [e, Units.val_neg, Matrix.det_neg]; simp
  unfold chi
  rw [← hB, h3]

theorem chi_mul (g h : W) : chi (g * h) = chi g * chi h := by
  obtain ⟨A, hA⟩ := g.2
  obtain ⟨B, hB⟩ := h.2
  rw [chi_eq hA, chi_eq hB, chi_eq (A := A * B) (by rw [map_mul, hA, hB]; rfl), Units.val_mul, Matrix.det_mul]
  push_cast
  ring

/-- **The elements of `W`**: an element of `SL₂(ℤ)` with sign `1`, or one followed by `z ↦ −z̄`, with sign `−1`. -/
theorem W_cases (g : W) : ∃ s : SL(2, ℤ),
    (chi g = 1 ∧ ∀ z : ℍ, g • z = s • z) ∨ (chi g = -1 ∧ ∀ z : ℍ, g • z = J • (s • z)) := by
  obtain ⟨A, hA⟩ := g.2
  rcases det_cases A with h | h
  · refine ⟨toSL A h, Or.inl ⟨by rw [chi_eq hA, h]; norm_num, fun z => ?_⟩⟩
    rw [W_smul, ← hA]; exact rho_of_det_one h z
  · refine ⟨toSL (JZ * A) (det_JZ_mul' h), Or.inr ⟨by rw [chi_eq hA, h]; norm_num, fun z => ?_⟩⟩
    rw [W_smul, ← hA]; exact rho_of_det_neg h z

theorem chi_sq (g : W) : chi g * chi g = 1 := by
  obtain ⟨s, h | h⟩ := W_cases g <;> rw [h.1] <;> norm_num

theorem chi_one : chi 1 = 1 := by
  rw [chi_eq (A := 1) (by rw [map_one]; rfl)]; simp

/-- Every element of `SL₂(ℤ)` acts as an element of `W` of sign `1`. -/
theorem exists_W_SL (s : SL(2, ℤ)) : ∃ g : W, chi g = 1 ∧ ∀ z : ℍ, g • z = s • z := by
  have h : (Matrix.SpecialLinearGroup.toGL s).val.det = 1 := s.2
  refine ⟨⟨rho (Matrix.SpecialLinearGroup.toGL s), _, rfl⟩, ?_, fun z => ?_⟩
  · rw [chi_eq rfl, h]; norm_num
  · rw [W_smul]
    exact (rho_of_det_one h z).trans rfl

/-- `z ↦ −z̄` is an element of `W` of sign `−1`. -/
theorem exists_W_J : ∃ g : W, chi g = -1 ∧ ∀ z : ℍ, g • z = J • z := by
  have h : JZ.val.det = -1 := by simp [JZ]
  refine ⟨⟨rho JZ, _, rfl⟩, ?_, fun z => ?_⟩
  · rw [chi_eq rfl, h]; norm_num
  · rw [W_smul, ← toR_JZ]
    rfl

/-! ## 3. The action is continuous, preserves the area and the distance -/

instance : Countable W := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable (GL (Fin 2) ℤ) := Units.val_injective.countable
  exact (MonoidHom.rangeRestrict_surjective rho).countable

theorem J_isometry : Isometry fun z : ℍ => J • z := by
  refine Isometry.of_dist_eq fun z w => ?_
  have h : Real.cosh (dist (J • z) (J • w)) = Real.cosh (dist z w) := by
    rw [cosh_dist', cosh_dist', J_re, J_re, J_im, J_im]
    ring
  exact (Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg h)

theorem SL_isometry (s : SL(2, ℤ)) : Isometry fun z : ℍ => s • z :=
  isometry_smul ℍ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) s)

/-- `W` acts by isometries. -/
instance : IsIsometricSMul W ℍ := ⟨fun g => by
  obtain ⟨s, h | h⟩ := W_cases g
  · rw [show (fun z : ℍ => g • z) = fun z => s • z from funext h.2]
    exact SL_isometry s
  · rw [show (fun z : ℍ => g • z) = (fun z => J • z) ∘ fun z => s • z from funext h.2]
    exact J_isometry.comp (SL_isometry s)⟩

instance : SMulInvariantMeasure W ℍ volume := ⟨fun g t ht => by
  obtain ⟨A, hA⟩ := g.2
  have e : (fun z : ℍ => g • z) = fun z => toR A • z := funext fun z => by
    rw [W_smul, ← hA]; rfl
  rw [e]
  exact measure_preimage_smul_of_nullMeasurableSet ht.nullMeasurableSet (toR A)⟩

instance : MeasurableConstSMul W ℍ := ⟨fun g => (continuous_const_smul g).measurable⟩

/-! ## 4. The tile is a fundamental domain -/

/-- The lines `x = c` and the unit circle, which carry the walls. -/
def wallSet : Set ℍ := {z | z.re = 0 ∨ z.re = 1 / 2 ∨ Complex.normSq z = 1}

theorem volume_zero_of_image {t : Set ℍ} (h : volume (UpperHalfPlane.coe '' t) = 0) : volume t = 0 := by
  rw [volume_eq_lintegral, setLIntegral_measure_zero _ _ h]

theorem volume_line (c : ℝ) : volume {z : ℂ | z.re = c} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := ({c} : Set ℝ) ×ˢ univ) (measurableSet_singleton c |>.prod MeasurableSet.univ).nullMeasurableSet
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul] at h
  refine measure_mono_null (fun z hz => ?_) h
  exact ⟨hz, trivial⟩

theorem volume_wallSet : volume wallSet = 0 := by
  apply volume_zero_of_image
  have h3 : volume (Metric.sphere (0 : ℂ) 1) = 0 := Measure.addHaar_sphere volume 0 1
  refine measure_mono_null ?_ (measure_union_null (volume_line 0) (measure_union_null (volume_line (1 / 2)) h3))
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ?_)
    rw [mem_sphere_zero_iff_norm]
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (z : ℂ)]

/-- Every point of `ℍ` is moved into the tile or onto the walls. -/
theorem exists_mem_closed (z : ℍ) : ∃ g : W, g • z ∈ tile ∪ wallSet := by
  obtain ⟨s, h1, h2⟩ := ModularGroup.exists_smul_mem_fd z
  have key : ∀ w : ℍ, 0 ≤ w.re → w.re ≤ 1 / 2 → 1 ≤ Complex.normSq w → w ∈ tile ∪ wallSet := by
    intro w a b c
    rcases a.lt_or_eq with a | a
    · rcases b.lt_or_eq with b | b
      · rcases c.lt_or_eq with c | c
        · exact Or.inl ⟨a, b, c⟩
        · exact Or.inr (Or.inr (Or.inr c.symm))
      · exact Or.inr (Or.inr (Or.inl b))
    · exact Or.inr (Or.inl a.symm)
  obtain ⟨g, -, hg⟩ := exists_W_SL s
  rw [abs_le] at h2
  rcases le_total 0 (s • z).re with h | h
  · exact ⟨g, by rw [hg]; exact key _ h h2.2 h1⟩
  · obtain ⟨j, -, hj⟩ := exists_W_J
    refine ⟨j * g, ?_⟩
    rw [mul_smul, hg, hj]
    refine key _ ?_ ?_ ?_
    · rw [J_re]; linarith
    · rw [J_re]; linarith [h2.1]
    · rw [J_normSq]; exact h1

theorem eq_one_of_mem_tile {g : W} {z : ℍ} (hz : z ∈ tile) (h : g • z ∈ tile) : g = 1 := by
  obtain ⟨A, hA⟩ := g.2
  rw [W_smul, ← hA] at h
  have : rho A = 1 := by
    rcases tile_rigid hz h with e | e
    · rw [e, map_one]
    · rw [e, rho_neg, map_one]
  exact Subtype.ext (by rw [← hA, this]; rfl)

/-- **The tile is a fundamental domain of `W`** for the hyperbolic area. -/
theorem isFundamentalDomain_tile : IsFundamentalDomain W tile (volume : Measure ℍ) := by
  refine IsFundamentalDomain.mk'' measurableSet_tile.nullMeasurableSet ?_ (fun g hg => ?_)
    fun g => (measurePreserving_smul g volume).quasiMeasurePreserving
  · have h0 : volume (⋃ g : W, (fun z => g • z) ⁻¹' wallSet) = 0 := by
      refine measure_iUnion_null fun g => ?_
      rw [measure_preimage_smul, volume_wallSet]
    refine measure_mono_null (fun z hz => ?_) h0
    obtain ⟨g, h | h⟩ := exists_mem_closed z
    · exact absurd ⟨g, h⟩ hz
    · exact mem_iUnion.2 ⟨g, h⟩
  · refine Disjoint.aedisjoint (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ h
    exact hg (eq_one_of_mem_tile hz h)

/-! ## 5. Finitely many elements of `W` move a compact set to meet itself -/

theorem finite_meet_SL {K L : Set ℍ} (hK : IsCompact K) (hL : IsCompact L) :
    {s : SL(2, ℤ) | ∃ z ∈ K, s • z ∈ L}.Finite := by
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) hK hL
  let φ : SL(2, ℤ) → 𝒮ℒ := fun s => ⟨mapGL ℝ s, s, rfl⟩
  have hφ : Function.Injective φ := fun a b hab => by
    have : mapGL ℝ a = mapGL ℝ b := congrArg Subtype.val hab
    exact mapGL_injective this
  refine (h.preimage hφ.injOn).subset ?_
  rintro s ⟨z, hz, hs⟩
  exact ⟨s • z, ⟨z, hz, rfl⟩, hs⟩

/-- **Finitely many elements of `W` move `K` to meet `L`**, `K` and `L` compact. -/
theorem finite_meet {K L : Set ℍ} (hK : IsCompact K) (hL : IsCompact L) :
    {g : W | ∃ z ∈ K, g • z ∈ L}.Finite := by
  have h1 := finite_meet_SL hK hL
  have h2 := finite_meet_SL hK (hL.image J_isometry.continuous)
  choose f hf using fun g : W => W_cases g
  have hinj : ∀ g g' : W, f g = f g' → chi g = chi g' → g = g' := by
    intro g g' e1 e2
    refine Subtype.ext (Equiv.ext fun z => ?_)
    show g • z = g' • z
    rcases hf g with a | a <;> rcases hf g' with b | b
    · rw [a.2, b.2, e1]
    · rw [a.1, b.1] at e2; norm_num at e2
    · rw [a.1, b.1] at e2; norm_num at e2
    · rw [a.2, b.2, e1]
  have hfin := (h1.union h2).prod (Set.toFinite ({1, -1} : Set ℝ))
  refine Set.Finite.of_finite_image (f := fun g : W => (f g, chi g)) (hfin.subset ?_) ?_
  · rintro _ ⟨g, ⟨z, hz, hg⟩, rfl⟩
    rcases hf g with a | a
    · exact ⟨Or.inl ⟨z, hz, by rw [← a.2]; exact hg⟩, Or.inl a.1⟩
    · refine ⟨Or.inr ⟨z, hz, ⟨g • z, hg, ?_⟩⟩, Or.inr a.1⟩
      simp only [a.2]
      rw [smul_smul, ← sq, J_sq, one_smul]
  · intro g _ g' _ e
    exact hinj g g' (congrArg Prod.fst e) (congrArg Prod.snd e)

end RH.BilliardBound
