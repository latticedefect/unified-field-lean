import Vendor.Whole.Jan01.CuspBridge.HeckeCells

/-!
# Cusp bridge, part B5 (first piece): the Cartan decomposition of `GL_n(K)`

Tom, 2027-01-01: "do the bridge". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B5.

Over a nontrivially normed field `K` with an ultrametric norm and a uniformizer `ϖ` (`IsUnif`, OpenAI's `Sound.uniformizer`
without its degree clause), no completeness assumed, with `O = integers K` and `K₀ = GL_n(O)` (`K0 K n`):

* `isDVR`: `O` is a discrete valuation ring in Mathlib's sense (`IsDiscreteValuationRing`), `ϖ` irreducible in it
  (`unifO_irreducible`), every nonzero integer `ϖ^N` times a unit (`exists_pow_norm_eq_one`).
* `matrix_of_smith`: over any domain, a Smith normal form of the column span of `A` (`det A ≠ 0`) gives
  `A = P · diag(a) · C` with `P, C ∈ GL_n`.
* `cartan` (main, (a)): every `g ∈ GL_n(K)` is `k₁ · diag(ϖ^{m₁},…,ϖ^{m_n}) · k₂` with `k₁, k₂ ∈ K₀` and `m₁ ≥ … ≥ m_n`
  integers. The Smith normal form is Mathlib's (`Submodule.exists_smith_normal_form_of_rank_eq`, over the PID `O`).

**Duplicates.** The Cartan decomposition here duplicates Alpöge's `cartan_decomposition_holds` (and its general form
`cartan_decomp_gen`), `Ports/AlpogeRow0b/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Cartan.lean`, stated over
`v.adicCompletion F`; his file also has the uniqueness of the exponents (`cartan_decomposition_unique_holds`,
`cartan_unique_gen`), which this file lacks; uniqueness is proved here too, by minors, as `cartan_unique` in `Satake.lean`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Satake
open scoped Matrix
open IsLocalRing Module

namespace RH.CuspBridge

section dvr

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem isUnit_iff_norm (x : integers K) : IsUnit x ↔ ‖(x : K)‖ = 1 := by
  rw [← residue_ne_zero_iff_isUnit, ne_eq, residue_eq_zero_iff_norm]
  constructor
  · intro h; exact le_antisymm (norm_coe_le_one x) (not_lt.1 h)
  · intro h; rw [h]; exact lt_irrefl 1

theorem unif_norm_pos (ϖ : Kˣ) : 0 < ‖(ϖ : K)‖ := norm_pos_iff.2 ϖ.ne_zero

/-- Every nonzero integer is `ϖ^N` times a unit. -/
theorem exists_pow_norm_eq_one (ϖ : Kˣ) (hϖ : IsUnif ϖ) {x : K} (hx0 : x ≠ 0) (hx1 : ‖x‖ ≤ 1) :
    ∃ N : ℕ, ‖x / (ϖ : K) ^ N‖ = 1 := by
  classical
  have hpos := unif_norm_pos ϖ
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hex : ∃ k : ℕ, ‖(ϖ : K)‖ ^ (k + 1) < ‖x‖ := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hxpos hϖ.lt_one
    exact ⟨k, lt_of_le_of_lt (pow_le_pow_of_le_one hpos.le hϖ.lt_one.le (Nat.le_succ k)) hk⟩
  obtain ⟨N, hN, hmin⟩ : ∃ N : ℕ, ‖(ϖ : K)‖ ^ (N + 1) < ‖x‖ ∧ ∀ j < N, ¬ ‖(ϖ : K)‖ ^ (j + 1) < ‖x‖ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hle : ‖x‖ ≤ ‖(ϖ : K)‖ ^ N := by
    cases N with
    | zero => simpa using hx1
    | succ j => exact not_lt.1 (hmin j (Nat.lt_succ_self j))
  refine ⟨N, ?_⟩
  have hpN : 0 < ‖(ϖ : K)‖ ^ N := pow_pos hpos N
  have h1 : ‖x‖ / ‖(ϖ : K)‖ ^ N ≤ 1 := (div_le_one hpN).2 hle
  have h2 : ‖(ϖ : K)‖ < ‖x‖ / ‖(ϖ : K)‖ ^ N := by
    rw [lt_div_iff₀ hpN, ← pow_succ']; exact hN
  rw [norm_div, norm_pow]
  by_contra hne
  have h3 : ‖x / (ϖ : K) ^ N‖ < 1 := by rw [norm_div, norm_pow]; exact lt_of_le_of_ne h1 hne
  have h4 := hϖ.max _ h3
  rw [norm_div, norm_pow] at h4
  linarith

/-- The uniformizer as an integer. -/
def unifO (ϖ : Kˣ) (hϖ : IsUnif ϖ) : integers K := ⟨ϖ, (mem_integers_iff_norm _).2 hϖ.lt_one.le⟩

theorem unifO_irreducible (ϖ : Kˣ) (hϖ : IsUnif ϖ) : Irreducible (unifO ϖ hϖ) := by
  rw [irreducible_iff]
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · rw [isUnit_iff_norm] at h; exact absurd h (ne_of_lt hϖ.lt_one)
  · by_contra hc
    push_neg at hc
    obtain ⟨ha, hb⟩ := hc
    rw [isUnit_iff_norm] at ha hb
    have ha' := hϖ.max _ (lt_of_le_of_ne (norm_coe_le_one a) ha)
    have hb' := hϖ.max _ (lt_of_le_of_ne (norm_coe_le_one b) hb)
    have he : ‖(ϖ : K)‖ = ‖(a : K)‖ * ‖(b : K)‖ := by
      rw [← norm_mul]; exact congrArg (fun z : integers K => ‖(z : K)‖) hab
    have hpos := unif_norm_pos ϖ
    have h5 : ‖(a : K)‖ * ‖(b : K)‖ ≤ ‖(ϖ : K)‖ * ‖(ϖ : K)‖ :=
      mul_le_mul ha' hb' (norm_nonneg _) hpos.le
    have h6 : ‖(ϖ : K)‖ * ‖(ϖ : K)‖ < ‖(ϖ : K)‖ := by
      have := mul_lt_mul_of_pos_left hϖ.lt_one hpos
      linarith
    linarith

theorem hasFactorization (ϖ : Kˣ) (hϖ : IsUnif ϖ) :
    IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization (integers K) := by
  refine ⟨unifO ϖ hϖ, unifO_irreducible ϖ hϖ, fun {x} hx => ?_⟩
  have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨N, hN⟩ := exists_pow_norm_eq_one ϖ hϖ hx0 (norm_coe_le_one x)
  have hmem : (x : K) / (ϖ : K) ^ N ∈ integers K := (mem_integers_iff_norm _).2 hN.le
  have hu : IsUnit (⟨_, hmem⟩ : integers K) := (isUnit_iff_norm _).2 hN
  refine ⟨N, hu.unit, Subtype.ext ?_⟩
  have hϖ0 : (ϖ : K) ≠ 0 := ϖ.ne_zero
  rw [IsUnit.unit_spec]
  show (ϖ : K) ^ N * ((x : K) / (ϖ : K) ^ N) = x
  field_simp

/-- **`O` is a discrete valuation ring.** -/
theorem isDVR (ϖ : Kˣ) (hϖ : IsUnif ϖ) : IsDiscreteValuationRing (integers K) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization (hasFactorization ϖ hϖ)

end dvr

/-! ## Smith normal form to matrices -/

section smith

variable {n : ℕ}

/-- A Smith normal form of the column span of `A` (`det A ≠ 0`) gives `A = P · diag(a) · C` with `P, C` invertible. -/
theorem matrix_of_smith {R : Type} [CommRing R] [IsDomain R]
    (A : Matrix (Fin n) (Fin n) R) (hA : A.det ≠ 0)
    (b' : Basis (Fin n) R (Fin n → R)) (a : Fin n → R)
    (ab' : Basis (Fin n) R (LinearMap.range (Matrix.mulVecLin A)))
    (hab : ∀ i, (ab' i : Fin n → R) = a i • b' i) :
    ∃ P C : GL (Fin n) R, A = P.val * Matrix.diagonal a * C.val := by
  classical
  let b := Pi.basisFun R (Fin n)
  let P : GL (Fin n) R := ⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b',
    b'.toMatrix_mul_toMatrix_flip b⟩
  have hP : ∀ i j, P.val i j = b' j i := fun i j => by
    simp [P, Basis.toMatrix_apply, b]
  have hcol : ∀ j, A.col j ∈ LinearMap.range (Matrix.mulVecLin A) := fun j =>
    ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  let C : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ab'.repr ⟨_, hcol j⟩ i
  have hAC : A = P.val * Matrix.diagonal a * C := by
    ext k j
    have h := congrArg (fun v : LinearMap.range (Matrix.mulVecLin A) => (v : Fin n → R) k)
      (ab'.sum_repr ⟨_, hcol j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, hab,
      smul_eq_mul, Matrix.col_apply] at h
    rw [Matrix.mul_apply, ← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, hP]
    simp only [C, Matrix.of_apply]
    ring
  choose y hy using fun i => (ab' i).2
  let C' : Matrix (Fin n) (Fin n) R := Matrix.of fun k i => y i k
  have hAC' : A * C' = P.val * Matrix.diagonal a := by
    ext k i
    have h1 : (A * C') k i = (A *ᵥ y i) k := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, C']
    have h2 : A *ᵥ y i = (ab' i : Fin n → R) := hy i
    rw [h1, h2, hab, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal, hP, mul_comm]
  have hcancel : ∀ X Y : Matrix (Fin n) (Fin n) R, A * X = A * Y → X = Y := by
    intro X Y h
    have h2 : (A.adjugate * A) * X = (A.adjugate * A) * Y := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h]
    rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at h2
    ext i j
    have := congrFun (congrFun h2 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hA this
  have hC'C : C' * C = 1 :=
    hcancel _ _ (by rw [← Matrix.mul_assoc, hAC', ← hAC, Matrix.mul_one])
  have hCC' : C * C' = 1 := mul_eq_one_comm.1 hC'C
  exact ⟨P, ⟨C, C', hCC', hC'C⟩, hAC⟩

end smith

/-! ## The Cartan decomposition -/

section cartan

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}

/-- The diagonal matrix of a tuple of units. -/
def diagUnits {R : Type} [CommRing R] (d : Fin n → Rˣ) : GL (Fin n) R :=
  ⟨Matrix.diagonal fun i => (d i : R), Matrix.diagonal fun i => (((d i)⁻¹ : Rˣ) : R),
    by rw [Matrix.diagonal_mul_diagonal]; simp, by rw [Matrix.diagonal_mul_diagonal]; simp⟩

/-- `diag(ϖ^{m₁},…,ϖ^{m_n})`. -/
def diagPow (ϖ : Kˣ) (m : Fin n → ℤ) : MGL n K := diagUnits fun i => ϖ ^ m i

theorem diagPow_val (ϖ : Kˣ) (m : Fin n → ℤ) :
    (diagPow ϖ m).val = Matrix.diagonal fun i => (((ϖ ^ m i : Kˣ)) : K) := rfl

/-- **(a) The Cartan decomposition.** Every `g ∈ GL_n(K)` is `k₁ · diag(ϖ^{m₁},…,ϖ^{m_n}) · k₂` with `k₁, k₂ ∈ GL_n(O)` and
`m₁ ≥ … ≥ m_n`. -/
theorem cartan (ϖ : Kˣ) (hϖ : IsUnif ϖ) (g : MGL n K) :
    ∃ k₁ ∈ K0 K n, ∃ k₂ ∈ K0 K n, ∃ m : Fin n → ℤ, Antitone m ∧ g = k₁ * diagPow ϖ m * k₂ := by
  classical
  have := isDVR ϖ hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := ϖ.ne_zero
  -- scale `g` into the integers
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ i j, ‖(ϖ : K) ^ c * g.val i j‖ ≤ 1 := by
    set B := ∑ i, ∑ j, ‖g.val i j‖ + 1 with hB
    have hBpos : 0 < B := by positivity
    obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hBpos) hϖ.lt_one
    refine ⟨c, fun i j => ?_⟩
    have h1 : ‖g.val i j‖ ≤ ∑ j', ‖g.val i j'‖ :=
      Finset.single_le_sum (f := fun j' => ‖g.val i j'‖) (fun j' _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j', ‖g.val i j'‖ ≤ ∑ i', ∑ j', ‖g.val i' j'‖ :=
      Finset.single_le_sum (f := fun i' => ∑ j', ‖g.val i' j'‖)
        (fun i' _ => Finset.sum_nonneg fun j' _ => norm_nonneg _) (Finset.mem_univ i)
    have hij : ‖g.val i j‖ ≤ B := by rw [hB]; linarith
    rw [norm_mul, norm_pow]
    have h3 : ‖(ϖ : K)‖ ^ c * B < 1 := by
      have := mul_lt_mul_of_pos_right hc hBpos
      rwa [inv_mul_cancel₀ hBpos.ne'] at this
    have h4 := mul_le_mul_of_nonneg_left hij (pow_nonneg (norm_nonneg (ϖ : K)) c)
    linarith
  let A : Matrix (Fin n) (Fin n) (integers K) :=
    Matrix.of fun i j => ⟨(ϖ : K) ^ c * g.val i j, (mem_integers_iff_norm _).2 (hc i j)⟩
  have hAmap : (integers K).subtype.mapMatrix A = (ϖ : K) ^ c • g.val := by
    ext i j; rfl
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 := RingHom.map_det (integers K).subtype A
    rw [h0, map_zero, hAmap, Matrix.det_smul] at h1
    have h3 : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hϖ0)) h3 h1.symm
  -- the column span has full rank
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    intro v w hvw
    have h : (A.adjugate * A) *ᵥ v = (A.adjugate * A) *ᵥ w := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact congrArg _ hvw
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.one_mulVec] at h
    funext i
    have := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hdet this
  have hrank : finrank (integers K) (LinearMap.range (Matrix.mulVecLin A)) =
      finrank (integers K) (Fin n → integers K) :=
    (LinearEquiv.ofInjective _ hinj).finrank_eq.symm
  obtain ⟨b', a, ab', hab⟩ :=
    Submodule.exists_smith_normal_form_of_rank_eq (Pi.basisFun (integers K) (Fin n)) hrank
  have ha0 : ∀ i, ((a i : integers K) : K) ≠ 0 := by
    intro i h
    have hai : a i = 0 := Subtype.ext h
    apply ab'.ne_zero i
    apply Subtype.ext
    rw [hab, hai, zero_smul]; rfl
  choose N hN using fun i => exists_pow_norm_eq_one ϖ hϖ (ha0 i) (norm_coe_le_one (a i))
  -- sort the exponents
  let m₀ : Fin n → ℤ := fun i => (N i : ℤ) - c
  let σ := Tuple.sort (fun i => -m₀ i)
  have hmono := Tuple.monotone_sort (fun i => -m₀ i)
  have hanti : Antitone (m₀ ∘ σ) := fun i j hij => by
    have := hmono hij
    simp only [Function.comp_apply] at this ⊢
    linarith
  -- reindexed Smith data
  let a'' : Fin n → integers K := a ∘ σ
  have hab'' : ∀ i, ((ab'.reindex σ.symm) i : Fin n → integers K) = a'' i • (b'.reindex σ.symm) i := by
    intro i
    simp only [Basis.reindex_apply, Equiv.symm_symm, a'', Function.comp_apply, hab]
  obtain ⟨P, C, hPC⟩ := matrix_of_smith A hdet (b'.reindex σ.symm) a'' (ab'.reindex σ.symm) hab''
  -- the units
  have hmem : ∀ i, ((a'' i : integers K) : K) / (ϖ : K) ^ N (σ i) ∈ integers K :=
    fun i => (mem_integers_iff_norm _).2 (hN (σ i)).le
  have hu : ∀ i, IsUnit (⟨_, hmem i⟩ : integers K) := fun i => (isUnit_iff_norm _).2 (hN (σ i))
  let uO : Fin n → (integers K)ˣ := fun i => (hu i).unit
  have huO : ∀ i, (((uO i : integers K)) : K) = ((a'' i : integers K) : K) / (ϖ : K) ^ N (σ i) :=
    fun i => by simp only [uO, IsUnit.unit_spec]
  let k₁ := Matrix.GeneralLinearGroup.map (integers K).subtype (P * diagUnits uO)
  let k₂ := Matrix.GeneralLinearGroup.map (integers K).subtype C
  refine ⟨k₁, ⟨_, rfl⟩, k₂, ⟨_, rfl⟩, m₀ ∘ σ, hanti, ?_⟩
  -- the matrix identity
  have hD : Matrix.diagonal (fun i => ((a'' i : integers K) : K)) =
      (ϖ : K) ^ c • ((integers K).subtype.mapMatrix (diagUnits uO).val * (diagPow ϖ (m₀ ∘ σ)).val) := by
    rw [diagPow_val]
    have : (integers K).subtype.mapMatrix (diagUnits uO).val =
        Matrix.diagonal fun i => (((uO i : integers K)) : K) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [diagUnits, Matrix.diagonal_apply_eq]
      · simp [diagUnits, Matrix.diagonal_apply_ne _ hij]
    rw [this, Matrix.diagonal_mul_diagonal]
    ext i j
    rw [Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, smul_eq_mul, huO, Units.val_zpow_eq_zpow_val,
        Function.comp_apply, m₀]
      rw [zpow_sub₀ hϖ0, zpow_natCast, zpow_natCast]
      field_simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hmapdiag : (integers K).subtype.mapMatrix (Matrix.diagonal a'') =
      Matrix.diagonal (fun i => ((a'' i : integers K) : K)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hsc : (ϖ : K) ^ c • g.val = (ϖ : K) ^ c • (k₁ * diagPow ϖ (m₀ ∘ σ) * k₂).val := by
    rw [← hAmap, hPC, map_mul, map_mul, hmapdiag, hD, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [k₁, k₂, Units.val_mul, map_mul, Matrix.mul_assoc]
    rfl
  apply Units.ext
  exact smul_right_injective _ (pow_ne_zero c hϖ0) hsc

end cartan

end RH.CuspBridge

#print axioms RH.CuspBridge.isDVR
#print axioms RH.CuspBridge.matrix_of_smith
#print axioms RH.CuspBridge.cartan
