import Vendor.Whole.Dec29.WeilFamily.LAdicPassage
import Mathlib

/-!
# The `ℤ/ℓⁿ → ℚ_ℓ` passage, proved

Tom, 2026-12-29: "build the universal curve for tau too". `RH.WeilFamily.LAdicPassage ℓ G r` (in `LAdicPassage.lean`) asks that
a compatible system `ρₙ : G →* GL_r(ℤ/ℓⁿ⁺¹)` with open kernels be the entrywise reduction of one continuous
`σ : G →* GL_r(ℚ_ℓ)` with entries in `ℤ_ℓ`. Here:

* `lAdicPassage`: the passage holds for every group `G` whose left translations are continuous (`ContinuousConstSMul G G`).
  `lAdicPassage_of_isTopologicalGroup` is the form for topological groups, so for every étale `π₁`. The entries of `σ`
  are Mathlib's sequence-form inverse limit (`PadicInt.ofIntSeq`, `PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub`, the
  construction behind `cyclotomicCharacter`), multiplicativity is `PadicInt.ext_of_toZModPow`, and continuity is the local
  constancy of each entry modulo `ℓⁿ⁺¹` on the cosets of the open subgroup `ker ρₙ`.
* `lAdicPassage_unique`: the lift is unique.
* `not_lAdicPassage_sierpinski`: without continuous translations the passage fails. On `ℤ/2` with the open sets
  `∅, {1}, univ` the sign character has open kernels at every level. Its lift is forced to send the generator `a` to `−1`,
  and the preimage of `{1}ᶜ` would be `{a}`, which is not open. So `LAdicPassage ℓ G r` with only
  `[Group G] [TopologicalSpace G]` is false in general: the hypothesis `ContinuousConstSMul G G` is needed.
* `lAdicPassage_sign`: the test. On the discrete `ℤ/2` the sign system lifts to a continuous `σ` with `σ a = −1`.
-/

set_option autoImplicit false

noncomputable section

open Topology Filter

namespace RH.WeilFamily

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-! ## One entry: the inverse limit of a compatible sequence -/

/-- The integer sequence of a compatible system `xₙ ∈ ℤ/ℓⁿ⁺¹`, shifted so that its `k`-th term lives at level `ℓᵏ`. -/
def entrySeq (x : ∀ n : ℕ, ZMod (ℓ ^ (n + 1))) : ℕ → ℤ
  | 0 => 0
  | k + 1 => ((x k).val : ℤ)

theorem entrySeq_dvd (x : ∀ n : ℕ, ZMod (ℓ ^ (n + 1)))
    (hx : ∀ n, (ZMod.cast (x (n + 1)) : ZMod (ℓ ^ (n + 1))) = x n) :
    ∀ i, (ℓ : ℤ) ^ i ∣ entrySeq x (i + 1) - entrySeq x i
  | 0 => by simp
  | k + 1 => by
    have hne : NeZero (ℓ ^ (k + 1 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    have h : (((x k).val : ℤ) : ZMod (ℓ ^ (k + 1))) = (((x (k + 1)).val : ℤ) : ZMod (ℓ ^ (k + 1))) := by
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ← ZMod.cast_eq_val, hx k]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    simpa [entrySeq] using this

/-- The `ℓ`-adic integer of a compatible sequence. -/
def limEntry (x : ∀ n : ℕ, ZMod (ℓ ^ (n + 1)))
    (hx : ∀ n, (ZMod.cast (x (n + 1)) : ZMod (ℓ ^ (n + 1))) = x n) : ℤ_[ℓ] :=
  PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (entrySeq x) ℓ (entrySeq_dvd x hx))

theorem toZModPow_limEntry (x : ∀ n : ℕ, ZMod (ℓ ^ (n + 1)))
    (hx : ∀ n, (ZMod.cast (x (n + 1)) : ZMod (ℓ ^ (n + 1))) = x n) (n : ℕ) :
    PadicInt.toZModPow (n + 1) (limEntry x hx) = x n := by
  rw [limEntry, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (entrySeq x) ℓ (entrySeq_dvd x hx)]
  simp [entrySeq]

/-- Two `ℓ`-adic integers with the same reductions modulo every `ℓⁿ⁺¹` are equal. -/
theorem eq_of_toZModPow_succ {x y : ℤ_[ℓ]}
    (h : ∀ n, PadicInt.toZModPow (n + 1) x = PadicInt.toZModPow (n + 1) y) : x = y := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  cases n with
  | zero =>
    have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n => exact h n

/-- A function into `ℤ_ℓ` whose reductions modulo every `ℓⁿ⁺¹` are locally constant is continuous. -/
theorem continuous_of_toZModPow {X : Type*} [TopologicalSpace X] (f : X → ℤ_[ℓ])
    (hf : ∀ n x, ∀ᶠ y in 𝓝 x, PadicInt.toZModPow (n + 1) (f y) = PadicInt.toZModPow (n + 1) (f x)) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt ℓ hε
  filter_upwards [hf k x] with y hy
  rw [dist_eq_norm]
  have hmem : f y - f x ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ (k + 1)} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hy, sub_self]
  have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hmem
  have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le
  have h2 : (ℓ : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ (ℓ : ℝ) ^ (-(k : ℤ)) :=
    zpow_le_zpow_right₀ hℓ (by push_cast; omega)
  exact lt_of_le_of_lt (h1.trans h2) hk

/-! ## The matrix lift -/

section Lift

variable {G : Type*} [Group G] {r : ℕ} (ρ : ∀ n : ℕ, G →* GL (Fin r) (ZMod (ℓ ^ (n + 1))))
  (hρ : ∀ n g, Matrix.GeneralLinearGroup.map
      (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1)))) (ρ (n + 1) g) = ρ n g)

omit [Fact ℓ.Prime] in
include hρ in
theorem entry_compat (g : G) (i j : Fin r) (n : ℕ) :
    (ZMod.cast ((ρ (n + 1) g : Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1 + 1)))) i j) : ZMod (ℓ ^ (n + 1))) =
      (ρ n g : Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1)))) i j := by
  have := congrArg (fun A : GL (Fin r) (ZMod (ℓ ^ (n + 1))) =>
    (A : Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1)))) i j) (hρ n g)
  simpa [Matrix.GeneralLinearGroup.map_apply] using this

/-- The `ℤ_ℓ`-matrix of `g`: entrywise inverse limit of the matrices `ρₙ g`. -/
def liftMatrix (g : G) : Matrix (Fin r) (Fin r) ℤ_[ℓ] := fun i j =>
  limEntry (fun n => (ρ n g : Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1)))) i j) (entry_compat ρ hρ g i j)

theorem toZModPow_liftMatrix (g : G) (i j : Fin r) (n : ℕ) :
    PadicInt.toZModPow (n + 1) (liftMatrix ρ hρ g i j) =
      (ρ n g : Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1)))) i j :=
  toZModPow_limEntry _ _ n

theorem liftMatrix_one : liftMatrix ρ hρ 1 = 1 := by
  ext i j
  refine eq_of_toZModPow_succ fun n => ?_
  rw [toZModPow_liftMatrix, map_one, Units.val_one]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij]

theorem liftMatrix_mul (g h : G) : liftMatrix ρ hρ (g * h) = liftMatrix ρ hρ g * liftMatrix ρ hρ h := by
  ext i j
  refine eq_of_toZModPow_succ fun n => ?_
  rw [toZModPow_liftMatrix, map_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, toZModPow_liftMatrix, toZModPow_liftMatrix]

/-- The lift as a monoid hom into `ℤ_ℓ`-matrices. -/
def liftHom : G →* Matrix (Fin r) (Fin r) ℤ_[ℓ] where
  toFun := liftMatrix ρ hρ
  map_one' := liftMatrix_one ρ hρ
  map_mul' := liftMatrix_mul ρ hρ

/-- The lift `σ : G →* GL_r(ℚ_ℓ)`. -/
def liftRep : G →* GL (Fin r) ℚ_[ℓ] :=
  (Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))).comp (liftHom ρ hρ).toHomUnits

theorem liftRep_apply (g : G) (i j : Fin r) :
    (liftRep ρ hρ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]) i j = (liftMatrix ρ hρ g i j : ℚ_[ℓ]) := by
  simp only [liftRep, MonoidHom.comp_apply]
  rw [Matrix.GeneralLinearGroup.map_apply]
  rfl

end Lift

/-! ## The passage -/

/-- **The `ℤ/ℓⁿ → ℚ_ℓ` passage.** For a group whose left translations are continuous, every compatible system
`ρₙ : G →* GL_r(ℤ/ℓⁿ⁺¹)` with open kernels is the reduction of one continuous `σ : G →* GL_r(ℚ_ℓ)` with entries in
`ℤ_ℓ`. -/
theorem lAdicPassage (ℓ : ℕ) [Fact ℓ.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] (r : ℕ) : LAdicPassage ℓ G r := by
  intro ρ hker hρ
  -- `ρₙ` is constant near every point: on the open coset `g · ker ρₙ`.
  have hloc : ∀ n (g : G), ∀ᶠ h in 𝓝 g, ρ n h = ρ n g := by
    intro n g
    have hopen : IsOpen ((fun h : G => g⁻¹ • h) ⁻¹' ((ρ n).ker : Set G)) :=
      (hker n).preimage (continuous_const_smul g⁻¹)
    have hg : g ∈ (fun h : G => g⁻¹ • h) ⁻¹' ((ρ n).ker : Set G) := by
      simp [smul_eq_mul]
    filter_upwards [hopen.mem_nhds hg] with h hh
    simp only [Set.mem_preimage, smul_eq_mul, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv] at hh
    exact (inv_mul_eq_one.mp hh).symm
  have hentry : ∀ (i j : Fin r) (u : G → G), (∀ n (g : G), ∀ᶠ h in 𝓝 g, ρ n (u h) = ρ n (u g)) →
      Continuous fun g => (liftMatrix ρ hρ (u g) i j : ℚ_[ℓ]) := by
    intro i j u hu
    refine continuous_subtype_val.comp (continuous_of_toZModPow _ fun n g => ?_)
    filter_upwards [hu n g] with h hh
    simp only [toZModPow_liftMatrix, hh]
  refine ⟨liftRep ρ hρ, ?_, fun g i j => ⟨?_, fun n => ?_⟩⟩
  · refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Function.comp_apply, liftRep_apply]
      exact hentry i j id hloc
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [← map_inv, liftRep_apply]
      refine hentry i j (fun g => g⁻¹) fun n g => ?_
      filter_upwards [hloc n g] with h hh
      rw [map_inv, map_inv, hh]
  · rw [liftRep_apply]
    exact PadicInt.norm_le_one _
  · have : (⟨(liftRep ρ hρ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]) i j, by
        rw [liftRep_apply]; exact PadicInt.norm_le_one _⟩ : ℤ_[ℓ]) = liftMatrix ρ hρ g i j :=
      Subtype.ext (liftRep_apply ρ hρ g i j)
    rw [this, toZModPow_liftMatrix]

/-- **The passage for every topological group**, the form the étale fundamental group uses. -/
theorem lAdicPassage_of_isTopologicalGroup (ℓ : ℕ) [Fact ℓ.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (r : ℕ) : LAdicPassage ℓ G r :=
  lAdicPassage ℓ G r

/-- **The lift is unique**: two representations into `GL_r(ℚ_ℓ)` with `ℤ_ℓ` entries and the same reductions are equal. -/
theorem lAdicPassage_unique {G : Type*} [Group G] {r : ℕ}
    (ρ : ∀ n : ℕ, G →* GL (Fin r) (ZMod (ℓ ^ (n + 1)))) (σ σ' : G →* GL (Fin r) ℚ_[ℓ])
    (hσ : ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (ρ n g : Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1)))) i j)
    (hσ' : ∀ g i j, ∃ h : ‖(σ' g : Matrix (Fin r) (Fin r) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ' g : Matrix (Fin r) (Fin r) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (ρ n g : Matrix (Fin r) (Fin r) (ZMod (ℓ ^ (n + 1)))) i j) :
    σ = σ' := by
  ext g i j
  obtain ⟨h, hh⟩ := hσ g i j
  obtain ⟨h', hh'⟩ := hσ' g i j
  have := eq_of_toZModPow_succ (x := ⟨_, h⟩) (y := ⟨_, h'⟩) fun n => (hh n).trans (hh' n).symm
  exact congrArg Subtype.val this

/-! ## The sign character: the test, and the counterexample without continuous translations -/

/-- The character of `ℤ/2` sending the generator to `u`, for `u² = 1`. -/
def z2Char {M : Type*} [Group M] (u : M) (hu : u * u = 1) : Multiplicative (ZMod 2) →* M :=
  MonoidHom.mk' (fun x => u ^ (Multiplicative.toAdd x).val) (by
    intro a b
    have h2 : u ^ 2 = 1 := by rw [sq, hu]
    show u ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
    rw [ZMod.val_add, ← pow_eq_pow_mod _ h2, pow_add])

theorem z2Char_gen {M : Type*} [Group M] (u : M) (hu : u * u = 1) :
    z2Char u hu (Multiplicative.ofAdd 1) = u := by
  simp [z2Char, ZMod.val_one]

/-- `-1` in `GL₁`. -/
def negOneGL (R : Type*) [CommRing R] : GL (Fin 1) R := -1

theorem negOneGL_mul (R : Type*) [CommRing R] : negOneGL R * negOneGL R = 1 := by
  simp [negOneGL]

theorem z2_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  induction g using Multiplicative.rec with | _ a => ?_
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The sign system: `a ↦ −1` in `GL₁(ℤ/ℓⁿ⁺¹)` at every level. -/
def signSystem (ℓ : ℕ) (n : ℕ) : Multiplicative (ZMod 2) →* GL (Fin 1) (ZMod (ℓ ^ (n + 1))) :=
  z2Char (negOneGL _) (negOneGL_mul _)

theorem signSystem_gen (ℓ n : ℕ) : signSystem ℓ n (Multiplicative.ofAdd 1) = negOneGL _ :=
  z2Char_gen _ _

theorem signSystem_compat (ℓ : ℕ) (n : ℕ) (g : Multiplicative (ZMod 2)) :
    Matrix.GeneralLinearGroup.map
        (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n + 1))) (ZMod (ℓ ^ (n + 1)))) (signSystem ℓ (n + 1) g) =
      signSystem ℓ n g := by
  rcases z2_cases g with rfl | rfl
  · simp only [map_one]
  · rw [signSystem_gen, signSystem_gen]
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply]
    simp only [negOneGL, Units.val_neg, Units.val_one, Matrix.neg_apply, map_neg, Matrix.one_apply]
    split_ifs <;> simp only [map_one, map_zero]

/-- Any lift of the sign system sends the generator to `−1`. -/
theorem lift_sign_gen (ℓ : ℕ) [Fact ℓ.Prime] (σ : Multiplicative (ZMod 2) →* GL (Fin 1) ℚ_[ℓ])
    (hσ : ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) i j‖ ≤ 1,
      ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
        (signSystem ℓ n g : Matrix (Fin 1) (Fin 1) (ZMod (ℓ ^ (n + 1)))) i j) :
    (σ (Multiplicative.ofAdd 1) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 = -1 := by
  obtain ⟨h, hh⟩ := hσ (Multiplicative.ofAdd 1) 0 0
  let y : ℤ_[ℓ] := ⟨_, h⟩
  have : y = -1 := eq_of_toZModPow_succ fun n => by
    rw [hh n, signSystem_gen]
    simp [negOneGL]
  exact congrArg Subtype.val this

/-- **The test.** On the discrete `ℤ/2` the sign system lifts to a continuous `σ : ℤ/2 →* GL₁(ℚ_ℓ)` with `σ a = −1`. -/
theorem lAdicPassage_sign (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ σ : Multiplicative (ZMod 2) →* GL (Fin 1) ℚ_[ℓ], Continuous σ ∧
      (σ (Multiplicative.ofAdd 1) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 = -1 := by
  obtain ⟨σ, hσc, hσ⟩ := lAdicPassage_of_isTopologicalGroup ℓ (Multiplicative (ZMod 2)) 1 (signSystem ℓ)
    (fun _ => isOpen_discrete _) (signSystem_compat ℓ)
  exact ⟨σ, hσc, lift_sign_gen ℓ σ hσ⟩

/-- `ℤ/2` with the open sets `∅, {1}, univ`: a group whose topology does not make translations continuous. -/
def SierZ2 : Type := Multiplicative (ZMod 2)

instance : Group SierZ2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : TopologicalSpace SierZ2 := TopologicalSpace.generateFrom {{(1 : SierZ2)}}

/-- The generator of `SierZ2`. -/
def SierZ2.gen : SierZ2 := Multiplicative.ofAdd (1 : ZMod 2)

theorem SierZ2.eq_one_or_eq_gen (x : SierZ2) : x = 1 ∨ x = SierZ2.gen := by
  induction x using Multiplicative.rec with | _ a => ?_
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every open set of `SierZ2` that contains a point contains `1`. -/
theorem SierZ2.one_mem_of_isOpen {s : Set SierZ2} (hs : IsOpen s) {x : SierZ2} (hx : x ∈ s) :
    (1 : SierZ2) ∈ s := by
  induction hs with
  | basic t ht =>
    rw [Set.mem_singleton_iff] at ht
    subst ht
    rfl
  | univ => trivial
  | inter t u _ _ iht ihu => exact ⟨iht hx.1, ihu hx.2⟩
  | sUnion S _ ih =>
    obtain ⟨t, htS, hxt⟩ := hx
    exact ⟨t, htS, ih t htS hxt⟩

/-- Every set of `SierZ2` containing `1` is open (it is `{1}` or everything); in particular every subgroup is open. -/
theorem SierZ2.isOpen_of_one_mem {s : Set SierZ2} (h : (1 : SierZ2) ∈ s) : IsOpen s := by
  by_cases hg : SierZ2.gen ∈ s
  · have : s = Set.univ := Set.eq_univ_of_forall fun x => by
      rcases SierZ2.eq_one_or_eq_gen x with rfl | rfl
      · exact h
      · exact hg
    rw [this]
    exact isOpen_univ
  · have : s = {1} := by
      ext x
      rcases SierZ2.eq_one_or_eq_gen x with rfl | rfl
      · simp [h]
      · simp only [hg, Set.mem_singleton_iff, false_iff]
        intro hx
        exact hg (hx ▸ h)
    rw [this]
    exact TopologicalSpace.isOpen_generateFrom_of_mem rfl

/-- **Without continuous translations the passage fails.** On `SierZ2` the sign system has open kernels and is compatible,
but no continuous lift exists. -/
theorem not_lAdicPassage_sierpinski (ℓ : ℕ) [Fact ℓ.Prime] : ¬ LAdicPassage ℓ SierZ2 1 := by
  intro hP
  obtain ⟨σ, hσc, hσ⟩ := hP (fun n => (signSystem ℓ n : SierZ2 →* GL (Fin 1) (ZMod (ℓ ^ (n + 1)))))
    (fun n => SierZ2.isOpen_of_one_mem (one_mem _)) (signSystem_compat ℓ)
  have hgen : (σ SierZ2.gen : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 = -1 :=
    lift_sign_gen ℓ (σ : Multiplicative (ZMod 2) →* GL (Fin 1) ℚ_[ℓ]) hσ
  have hne : σ SierZ2.gen ≠ 1 := by
    intro h1
    rw [h1, Units.val_one, Matrix.one_apply_eq] at hgen
    norm_num at hgen
  have hopen : IsOpen (σ ⁻¹' {(1 : GL (Fin 1) ℚ_[ℓ])}ᶜ) := isOpen_compl_singleton.preimage hσc
  have h1 := SierZ2.one_mem_of_isOpen hopen (x := SierZ2.gen) hne
  exact h1 (map_one σ)

end RH.WeilFamily
