import Vendor.Whole.Jan01.EichlerTrace.PartD3a

/-!
# Part D3b: Eichler's sum is the number of double cosets `K^× \ X_f / Λ̂^×`

For a root `α₀` of `X² − sX + n` (`s² < 4n`) in a definite `B`, an order `Λ` and a conductor `f`:

  `Σ_{[x] ∈ B^× \ B̂^× / Λ̂^×} condEmbeddingCount O_x s n f = #(K^× \ X_f / Λ̂^×)`   (`sum_condEmbeddingCount_eq_card_embQuot`)

with `X_f = {x : α₀ ∈ O_x, of conductor f}` (`condSet`) and `K^×` the centraliser of `α₀` in `B^×` (`centralUnits`).
The bijection sends `([x], [d])` to `[β x]`, `β d β⁻¹ = α₀` (Skolem–Noether, `exists_conj_datum`): the same double-coset
bookkeeping as `RH.OggTheorem.Root.ncard_stableClasses_le`, there an injection, here a bijection. FLT's
`mem_conjByFiniteIdele_diagonal_mul_iff` moves `O_x` along `B^×`, `conjByFiniteIdele_mul_eq_of_mem_finiteIdeleStabilizer`
along `Λ̂^×`, and Part A's `cj_coset_eq_iff` identifies `O_x^×` with `B^× ∩ x Λ̂^× x⁻¹`.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra

namespace RH.EichlerTrace.D3

variable {a b : ℚ}

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-! ## The centraliser, the set `X_f`, the double cosets -/

/-- The centraliser of `α₀` in `B^×`: `ℚ(α₀)^×` when `α₀ ∉ ℚ`. -/
def centralUnits (α₀ : ℍ[ℚ, a, b]) : Subgroup (ℍ[ℚ, a, b])ˣ where
  carrier := {κ | (κ : ℍ[ℚ, a, b]) * α₀ = α₀ * κ}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at *
    calc ((x⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α₀
        = ((x⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * (α₀ * x) * ((x⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = ((x⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * (x * α₀) * ((x⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by rw [hx]
      _ = α₀ * ((x⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem mem_centralUnits {α₀ : ℍ[ℚ, a, b]} {κ : (ℍ[ℚ, a, b])ˣ} :
    κ ∈ centralUnits α₀ ↔ (κ : ℍ[ℚ, a, b]) * α₀ = α₀ * κ := Iff.rfl

/-- `K^×` on the diagonal of `B̂^×`. -/
noncomputable def Kdiag (α₀ : ℍ[ℚ, a, b]) : Subgroup (𝔸H)ˣ :=
  (centralUnits α₀).map (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b])

/-- `X_f`: the finite ideles `x` with `α₀ ∈ O_x = B ∩ x Λ̂ x⁻¹`, of conductor `f`. -/
def condSet (Λ : Submodule ℤ ℍ[ℚ, a, b]) (α₀ : ℍ[ℚ, a, b]) (f : ℕ) : Set (𝔸H)ˣ :=
  {x | α₀ ∈ Submodule.conjByFiniteIdele Λ x ∧ HasEmbeddingConductor (Submodule.conjByFiniteIdele Λ x) α₀ f}

/-- **`K^× \ X_f / Λ̂^×`.** -/
def embQuot (Λ : Submodule ℤ ℍ[ℚ, a, b]) (α₀ : ℍ[ℚ, a, b]) (f : ℕ) : Type :=
  {q : DoubleCoset.Quotient ((Kdiag α₀ : Subgroup (𝔸H)ˣ) : Set (𝔸H)ˣ)
      ((Submodule.finiteIdeleStabilizer Λ : Subgroup (𝔸H)ˣ) : Set (𝔸H)ˣ) //
    ∃ x ∈ condSet Λ α₀ f, DoubleCoset.mk (Kdiag α₀) (Submodule.finiteIdeleStabilizer Λ) x = q}

/-- The classes counted by `condEmbeddingCount`. -/
abbrev condClasses (O : Submodule ℤ ℍ[ℚ, a, b]) (t n : ℤ) (f : ℕ) : Type :=
  {c : EmbeddingClassSet O t n // ∃ d : EmbeddingDatum O t n, Quot.mk _ d = c ∧ d.HasConductor f}

/-! ## Conjugation -/

theorem conj_lin (δ : (ℍ[ℚ, a, b])ˣ) (c e : ℚ) (y : ℍ[ℚ, a, b]) :
    ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * (c • (1 : ℍ[ℚ, a, b]) + e • y) * δ =
      c • (1 : ℍ[ℚ, a, b]) + e • (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * y * δ) := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, Units.inv_mul]

theorem conj_smul (δ : (ℍ[ℚ, a, b])ˣ) (c : ℚ) (y : ℍ[ℚ, a, b]) :
    ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * (c • y) * δ = c • (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * y * δ) := by
  simp only [mul_smul_comm, smul_mul_assoc]

theorem conj_conj_inv (δ : (ℍ[ℚ, a, b])ˣ) (y : ℍ[ℚ, a, b]) :
    ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * ((δ : ℍ[ℚ, a, b]) * y * ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b])) * δ = y := by
  simp [mul_assoc]

theorem conj_inv_conj (δ : (ℍ[ℚ, a, b])ˣ) (y : ℍ[ℚ, a, b]) :
    (δ : ℍ[ℚ, a, b]) * (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * y * δ) * ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = y := by
  simp [mul_assoc]

/-- The predicate of `HasEmbeddingConductor` at `g`. -/
def CondAt (O : Submodule ℤ ℍ[ℚ, a, b]) (α : ℍ[ℚ, a, b]) (g : ℕ) : Prop :=
  ∀ x ∈ O, (∃ c e : ℚ, x = c • (1 : ℍ[ℚ, a, b]) + e • α) →
    ∃ p q : ℤ, (g : ℚ) • x = (p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α

theorem hasEmbeddingConductor_iff (O : Submodule ℤ ℍ[ℚ, a, b]) (α : ℍ[ℚ, a, b]) (f : ℕ) :
    HasEmbeddingConductor O α f ↔ CondAt O α f ∧ ∀ g : ℕ, 0 < g → g < f → ¬ CondAt O α g := Iff.rfl

theorem condAt_of_conj {O O' : Submodule ℤ ℍ[ℚ, a, b]} (δ : (ℍ[ℚ, a, b])ˣ)
    (hO : ∀ z, z ∈ O' ↔ ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * z * δ ∈ O) {α α' : ℍ[ℚ, a, b]}
    (hα : ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α' * δ = α) (g : ℕ) (h : CondAt O α g) : CondAt O' α' g := by
  rintro x hx ⟨c, e, rfl⟩
  have hx' := (hO _).1 hx
  rw [conj_lin, hα] at hx'
  obtain ⟨p, q, hpq⟩ := h _ hx' ⟨c, e, rfl⟩
  refine ⟨p, q, ?_⟩
  calc (g : ℚ) • (c • (1 : ℍ[ℚ, a, b]) + e • α')
      = (δ : ℍ[ℚ, a, b]) * (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * ((g : ℚ) • (c • (1 : ℍ[ℚ, a, b]) + e • α')) * δ) *
          ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := (conj_inv_conj _ _).symm
    _ = (δ : ℍ[ℚ, a, b]) * ((p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α) * ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by
          rw [conj_smul, conj_lin, hα, hpq]
    _ = (δ : ℍ[ℚ, a, b]) * (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * ((p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α') * δ) *
          ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by rw [conj_lin, hα]
    _ = _ := conj_inv_conj _ _

theorem condAt_conj_iff {O O' : Submodule ℤ ℍ[ℚ, a, b]} (δ : (ℍ[ℚ, a, b])ˣ)
    (hO : ∀ z, z ∈ O' ↔ ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * z * δ ∈ O) {α α' : ℍ[ℚ, a, b]}
    (hα : ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α' * δ = α) (g : ℕ) : CondAt O' α' g ↔ CondAt O α g := by
  refine ⟨condAt_of_conj δ⁻¹ (fun z => ?_) ?_ g, condAt_of_conj δ hO hα g⟩
  · rw [hO, inv_inv, conj_conj_inv]
  · rw [inv_inv, ← hα, conj_inv_conj]

/-- **The conductor moves with the conjugation.** -/
theorem hasEmbeddingConductor_conj_iff {O O' : Submodule ℤ ℍ[ℚ, a, b]} (δ : (ℍ[ℚ, a, b])ˣ)
    (hO : ∀ z, z ∈ O' ↔ ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * z * δ ∈ O) {α α' : ℍ[ℚ, a, b]}
    (hα : ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α' * δ = α) (f : ℕ) :
    HasEmbeddingConductor O' α' f ↔ HasEmbeddingConductor O α f := by
  rw [hasEmbeddingConductor_iff, hasEmbeddingConductor_iff, condAt_conj_iff δ hO hα]
  simp only [condAt_conj_iff δ hO hα]

theorem isQuadraticDatum_conj (δ : (ℍ[ℚ, a, b])ˣ) {t n : ℤ} {α : ℍ[ℚ, a, b]} (hα : IsQuadraticDatum t n α) :
    IsQuadraticDatum t n (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α * (δ : ℍ[ℚ, a, b])) := by
  have h : α * α - (t : ℚ) • α + (n : ℚ) • (1 : ℍ[ℚ, a, b]) = 0 := hα
  show _ = _
  have e : ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α * δ * (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α * δ) -
      (t : ℚ) • (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α * δ) + (n : ℚ) • (1 : ℍ[ℚ, a, b]) =
      ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * (α * α - (t : ℚ) • α + (n : ℚ) • (1 : ℍ[ℚ, a, b])) * δ := by
    have h1 : ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α * δ * (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α * δ) =
        ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * (α * α) * δ := by
      simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [h1]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, Units.inv_mul]
  rw [e, h, mul_zero, zero_mul]

/-- From `β d = α₀ β`: `β⁻¹ α₀ β = d`. -/
theorem conj_eq_of_mul_eq {β : (ℍ[ℚ, a, b])ˣ} {d α₀ : ℍ[ℚ, a, b]} (h : (β : ℍ[ℚ, a, b]) * d = α₀ * β) :
    ((β⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α₀ * β = d := by
  rw [mul_assoc, ← h, ← mul_assoc, Units.inv_mul, one_mul]

/-! ## Units of `O_x` and the adelic stabiliser -/

section Adelic

variable (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)

theorem mem_conj_diag_mul_iff (δ : (ℍ[ℚ, a, b])ˣ) (x : (𝔸H)ˣ) (z : ℍ[ℚ, a, b]) :
    z ∈ Submodule.conjByFiniteIdele Λ (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] δ * x) ↔
      ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * z * δ ∈ Submodule.conjByFiniteIdele Λ x :=
  P2MW.S_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring.CerednikDrinfeld.LevelOneDeuringAssembly.mem_conjByFiniteIdele_diagonal_mul_iff
    Λ δ x z

include hΛ in
theorem conj_mul_stab (x u : (𝔸H)ˣ) (hu : u ∈ Submodule.finiteIdeleStabilizer Λ) :
    Submodule.conjByFiniteIdele Λ (x * u) = Submodule.conjByFiniteIdele Λ x :=
  Submodule.conjByFiniteIdele_mul_eq_of_mem_finiteIdeleStabilizer Λ hΛ.one_mem
    (fun _ _ hx hy => hΛ.mul_mem hx hy) x u hu

include hΛ in
/-- **`O_x^× = B^× ∩ x Λ̂^× x⁻¹`.** -/
theorem isUnitOf_conj_iff (x : (𝔸H)ˣ) (γ : (ℍ[ℚ, a, b])ˣ) :
    IsUnitOf (Submodule.conjByFiniteIdele Λ x) (γ : ℍ[ℚ, a, b]) ↔
      x⁻¹ * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ * x ∈ Submodule.finiteIdeleStabilizer Λ := by
  have := PartA.cj_coset_eq_iff Λ hΛ x 1 γ
  rw [QuotientGroup.eq, inv_one, one_mul] at this
  rw [← this]
  simp [PartA.cj]

/-- A unit of `O` as a unit of `B`. -/
noncomputable def unitOfIsUnitOf {O : Submodule ℤ ℍ[ℚ, a, b]} {u : ℍ[ℚ, a, b]} (hu : IsUnitOf O u) : (ℍ[ℚ, a, b])ˣ where
  val := u
  inv := Classical.choose hu.2
  val_inv := (Classical.choose_spec hu.2).2.1
  inv_val := (Classical.choose_spec hu.2).2.2

theorem unitConj_equivalence {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) (t n : ℤ) :
    Equivalence (UnitConj (Λ := O) (t := t) (n := n)) where
  refl d := ⟨1, ⟨hO.one_mem, 1, hO.one_mem, one_mul 1, one_mul 1⟩, by rw [mul_one, one_mul]⟩
  symm := by
    rintro d d' ⟨u, ⟨hu, v, hv, huv, hvu⟩, h⟩
    refine ⟨v, ⟨hv, u, hu, hvu, huv⟩, ?_⟩
    calc d.1 * v = v * u * d.1 * v := by rw [hvu, one_mul]
      _ = v * (d'.1 * u) * v := by rw [h, mul_assoc v]
      _ = v * d'.1 := by rw [mul_assoc, mul_assoc, huv, mul_one]
  trans := by
    rintro d d' d'' ⟨u, ⟨hu, v, hv, huv, hvu⟩, h⟩ ⟨u', ⟨hu', v', hv', huv', hvu'⟩, h'⟩
    refine ⟨u' * u, ⟨hO.mul_mem hu' hu, v * v', hO.mul_mem hv hv', ?_, ?_⟩, ?_⟩
    · rw [mul_assoc, ← mul_assoc u, huv, one_mul, huv']
    · rw [mul_assoc, ← mul_assoc v', hvu', one_mul, hvu]
    · rw [← mul_assoc, h', mul_assoc, h, mul_assoc]

end Adelic

/-! ## The bijection -/

section Bijection

variable (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
  {s n : ℤ} (hs : s ^ 2 < 4 * n) {α₀ : ℍ[ℚ, a, b]} (hα₀ : IsQuadraticDatum s n α₀) (f : ℕ)

include ha hb hΛ hs in
theorem finite_condClasses (x : (𝔸H)ˣ) : Finite (condClasses (Submodule.conjByFiniteIdele Λ x) s n f) := by
  haveI := finite_embeddingDatum ha hb (QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛ x) hs
  haveI : Finite (EmbeddingClassSet (Submodule.conjByFiniteIdele Λ x) s n) := by
    unfold EmbeddingClassSet; infer_instance
  infer_instance

/-- The chosen representative of a class, and the unit moving it to `α₀`. -/
noncomputable def repOf {x : (𝔸H)ˣ} (c : condClasses (Submodule.conjByFiniteIdele Λ x) s n f) :
    EmbeddingDatum (Submodule.conjByFiniteIdele Λ x) s n :=
  Classical.choose c.2

theorem repOf_spec {x : (𝔸H)ˣ} (c : condClasses (Submodule.conjByFiniteIdele Λ x) s n f) :
    Quot.mk _ (repOf Λ f c) = c.1 ∧ (repOf Λ f c).HasConductor f :=
  Classical.choose_spec c.2

include ha hb hs hα₀ in
theorem exists_mover {O : Submodule ℤ ℍ[ℚ, a, b]} (d : EmbeddingDatum O s n) :
    ∃ β : (ℍ[ℚ, a, b])ˣ, (β : ℍ[ℚ, a, b]) * d.1 = α₀ * β :=
  exists_conj_datum ha hb hs d.2.2 hα₀

noncomputable def mover {O : Submodule ℤ ℍ[ℚ, a, b]} (d : EmbeddingDatum O s n) : (ℍ[ℚ, a, b])ˣ :=
  Classical.choose (exists_mover ha hb hs hα₀ d)

theorem mover_spec {O : Submodule ℤ ℍ[ℚ, a, b]} (d : EmbeddingDatum O s n) :
    (mover ha hb hs hα₀ d : ℍ[ℚ, a, b]) * d.1 = α₀ * mover ha hb hs hα₀ d :=
  Classical.choose_spec (exists_mover ha hb hs hα₀ d)

/-- `β x ∈ X_f` when `β d β⁻¹ = α₀` and `d ∈ O_x` has conductor `f`. -/
theorem mem_condSet_of_mover {x : (𝔸H)ˣ} {d : ℍ[ℚ, a, b]} (hd : d ∈ Submodule.conjByFiniteIdele Λ x)
    (hdf : HasEmbeddingConductor (Submodule.conjByFiniteIdele Λ x) d f) {β : (ℍ[ℚ, a, b])ˣ}
    (hβ : (β : ℍ[ℚ, a, b]) * d = α₀ * β) :
    Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * x ∈ condSet Λ α₀ f := by
  have hconj := conj_eq_of_mul_eq hβ
  refine ⟨?_, ?_⟩
  · rw [mem_conj_diag_mul_iff, hconj]; exact hd
  · rw [hasEmbeddingConductor_conj_iff β (mem_conj_diag_mul_iff Λ β x) hconj]; exact hdf

/-- The map `([x], [d]) ↦ [β x]`. -/
noncomputable def toEmbQuot :
    (Σ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
      condClasses (Submodule.conjByFiniteIdele Λ (Quotient.out i)) s n f) → embQuot Λ α₀ f :=
  fun ⟨i, c⟩ => ⟨DoubleCoset.mk (Kdiag α₀) (Submodule.finiteIdeleStabilizer Λ)
      (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (mover ha hb hs hα₀ (repOf Λ f c)) * Quotient.out i),
    _, mem_condSet_of_mover Λ f (repOf Λ f c).2.1 (repOf_spec Λ f c).2 (mover_spec ha hb hs hα₀ _), rfl⟩

include hΛ in
theorem toEmbQuot_injective : Function.Injective (toEmbQuot ha hb Λ hs hα₀ f) := by
  rintro ⟨i, c⟩ ⟨i', c'⟩ h
  have h' := congrArg Subtype.val h
  simp only [toEmbQuot] at h'
  obtain ⟨k₁, hk₁, k, hk, hkk⟩ := (DoubleCoset.eq _ _ _ _).1 h'
  obtain ⟨κ, hκ, rfl⟩ := Subgroup.mem_map.1 hk₁
  set β := mover ha hb hs hα₀ (repOf Λ f c)
  set β' := mover ha hb hs hα₀ (repOf Λ f c')
  -- the classes agree
  have hx : Quotient.out i' = Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] (β'⁻¹ * κ * β) * Quotient.out i * k := by
    calc Quotient.out i' = (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β')⁻¹ *
          (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β' * Quotient.out i') := by group
      _ = (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β')⁻¹ * (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] κ *
          (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] β * Quotient.out i) * k) := by rw [hkk]
      _ = _ := by simp only [map_mul, map_inv]; group
  have hii : i = i' := by
    have e1 : ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) (Quotient.out i') = i' := DoubleCoset.out_eq' _ _ i'
    have e2 : ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) (Quotient.out i) = i := DoubleCoset.out_eq' _ _ i
    rw [← e1, ← e2, hx, ClassSet.mk_mul_of_mem _ _ hk, ClassSet.mk_diagonal_mul]
  subst hii
  -- the unit `γ = β'⁻¹ κ β` of `O_x`
  set γ := β'⁻¹ * κ * β
  have hγ : IsUnitOf (Submodule.conjByFiniteIdele Λ (Quotient.out i)) (γ : ℍ[ℚ, a, b]) := by
    rw [isUnitOf_conj_iff Λ hΛ]
    have : (Quotient.out i)⁻¹ * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ * Quotient.out i = k⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      calc (Quotient.out i)⁻¹ * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ * Quotient.out i * k
          = (Quotient.out i)⁻¹ * (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ * Quotient.out i * k) := by group
        _ = 1 := by rw [← hx, inv_mul_cancel]
    rw [this]
    exact inv_mem hk
  have hd := mover_spec ha hb hs hα₀ (repOf Λ f c)
  have hd' := mover_spec ha hb hs hα₀ (repOf Λ f c')
  have hconj : UnitConj (repOf Λ f c) (repOf Λ f c') := by
    refine ⟨γ, hγ, ?_⟩
    have hκ' : (κ : ℍ[ℚ, a, b]) * α₀ = α₀ * κ := hκ
    have e1 : (repOf Λ f c).1 = ((β⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α₀ * β := (conj_eq_of_mul_eq hd).symm
    have e2 : (repOf Λ f c').1 = ((β'⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α₀ * β' := (conj_eq_of_mul_eq hd').symm
    rw [e1, e2]
    simp only [γ, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc α₀ (κ : ℍ[ℚ, a, b]), ← hκ', mul_assoc]
  have hq : Quot.mk _ (repOf Λ f c) = Quot.mk _ (repOf Λ f c') := Quot.sound hconj
  rw [(repOf_spec Λ f c).1, (repOf_spec Λ f c').1] at hq
  have hcc : c = c' := Subtype.ext hq
  rw [hcc]

include hΛ in
theorem toEmbQuot_surjective : Function.Surjective (toEmbQuot ha hb Λ hs hα₀ f) := by
  rintro ⟨q, x, hx, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x := ⟨_, rfl⟩
  have hout : ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) (Quotient.out i) =
      ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x := (DoubleCoset.out_eq' _ _ i).trans hi
  obtain ⟨h₁, hh₁, k, hk, hxk⟩ := (DoubleCoset.eq _ _ _ _).1 hout
  obtain ⟨δ, rfl⟩ := MonoidHom.mem_range.1 hh₁
  set x' := Quotient.out i with hx'
  have hOx : ∀ z, z ∈ Submodule.conjByFiniteIdele Λ x ↔
      ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * z * δ ∈ Submodule.conjByFiniteIdele Λ x' := by
    intro z
    rw [hxk, conj_mul_stab Λ hΛ _ _ hk, mem_conj_diag_mul_iff]
  have hd₀mem := (hOx α₀).1 hx.1
  have hd₀dat := isQuadraticDatum_conj δ hα₀
  have hd₀f : HasEmbeddingConductor (Submodule.conjByFiniteIdele Λ x')
      (((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α₀ * δ) f := by
    refine (hasEmbeddingConductor_conj_iff δ⁻¹ (fun z => ?_) ?_ f).2 hx.2
    · rw [hOx, inv_inv, conj_conj_inv]
    · rw [inv_inv, conj_inv_conj]
  let d₀ : EmbeddingDatum (Submodule.conjByFiniteIdele Λ x') s n := ⟨_, hd₀mem, hd₀dat⟩
  let c : condClasses (Submodule.conjByFiniteIdele Λ x') s n f := ⟨Quot.mk _ d₀, d₀, rfl, hd₀f⟩
  refine ⟨⟨i, c⟩, ?_⟩
  apply Subtype.ext
  simp only [toEmbQuot]
  have hO' := QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛ x'
  have hrep : Quot.mk _ (repOf Λ f c) = Quot.mk _ d₀ := (repOf_spec Λ f c).1
  obtain ⟨w, hw, hwd⟩ := ((unitConj_equivalence hO' s n).eqvGen_iff).1 (Quot.eqvGen_exact hrep)
  set W := unitOfIsUnitOf hw with hW
  have hWw : (W : ℍ[ℚ, a, b]) = w := rfl
  set β := mover ha hb hs hα₀ (repOf Λ f c) with hβdef
  have hβ := mover_spec ha hb hs hα₀ (repOf Λ f c)
  rw [← hβdef] at hβ
  set κ₁ := β * W⁻¹ * δ⁻¹ with hκ₁
  have hκ₁c : κ₁ ∈ centralUnits α₀ := by
    rw [mem_centralUnits]
    have e1 : ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α₀ = d₀.1 * ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by
      show _ = ((δ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * α₀ * δ * _
      rw [mul_assoc _ (δ : ℍ[ℚ, a, b]), Units.mul_inv, mul_one]
    have e2 : ((W⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * d₀.1 = (repOf Λ f c).1 * ((W⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by
      rw [← hWw] at hwd
      calc ((W⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * d₀.1
          = ((W⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * (d₀.1 * W) * ((W⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by
            rw [mul_assoc _ _ ((W⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]), mul_assoc d₀.1, Units.mul_inv, mul_one]
        _ = _ := by rw [hwd]; simp [mul_assoc]
    simp only [hκ₁, Units.val_mul, mul_assoc]
    rw [e1, ← mul_assoc ((W⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]), e2, ← mul_assoc (β : ℍ[ℚ, a, b]),
      ← mul_assoc (β : ℍ[ℚ, a, b]), hβ]
    simp only [mul_assoc]
  have hk₂ : x'⁻¹ * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] W * x' ∈ Submodule.finiteIdeleStabilizer Λ :=
    (isUnitOf_conj_iff Λ hΛ x' W).1 hw
  refine (DoubleCoset.eq _ _ _ _).2 ⟨Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] κ₁⁻¹,
    Subgroup.mem_map_of_mem _ (inv_mem hκ₁c), (x'⁻¹ * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] W * x')⁻¹ * k,
    mul_mem (inv_mem hk₂) hk, ?_⟩
  rw [hxk, hκ₁]
  simp only [map_mul, map_inv]
  rw [← hx']
  group

include ha hb hΛ hs hα₀ in
/-- **Eichler's sum is the number of double cosets `K^× \ X_f / Λ̂^×`.** -/
theorem sum_condEmbeddingCount_eq_card_embQuot [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] :
    ∑ i : ClassSet (Submodule.finiteIdeleStabilizer Λ),
        (condEmbeddingCount (Submodule.conjByFiniteIdele Λ i.out) s n f : ℚ) = Nat.card (embQuot Λ α₀ f) := by
  haveI := fun i : ClassSet (Submodule.finiteIdeleStabilizer Λ) =>
    finite_condClasses ha hb Λ hΛ hs f (Quotient.out i)
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨toEmbQuot_injective ha hb Λ hΛ hs hα₀ f,
    toEmbQuot_surjective ha hb Λ hΛ hs hα₀ f⟩), Nat.card_sigma]
  push_cast
  rfl

end Bijection

end RH.EichlerTrace.D3
