import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerField
import Definitions.Def_QuaternionAlgebra_Order

/-!
# Ideals of `𝒪_K` acting on lattices of a quaternion algebra

Let `ω` be an element of `B = ℍ[ℚ, a, b]` with `ω² = −p` (`Root`), `Θ = ω` when `p ≡ 1 mod 4` and `Θ = (1 + ω)/2` when
`p ≡ 3 mod 4` (`Root.theta`), so `Θ² = tΘ − n` as for the generator `θ` of `𝒪_K`, `K = ℚ(√−p)` (`qfield p`).

* `Root.emb`: the embedding `K → B`, `θ ↦ Θ`; `Root.emb_add_mul_qθ`: `c + dθ ↦ c + dΘ`.
* `IsStable R I`: the lattice `I` is stable under left multiplication by `𝒪_K`; `isStable_iff_theta`: by `Θ` alone.
* `idealAct R 𝔞 I`: the lattice `𝔞 · I` spanned by the products `α y`, `α ∈ 𝔞`, `y ∈ I`. `idealAct_mul` (`(𝔞𝔟) · I =
  𝔞 · (𝔟 · I)`), `idealAct_top`, `idealAct_span_singleton` (a principal ideal acts by left multiplication),
  `idealAct_span_pair` (`(r, ℓ) · I = r I + ℓ I`), `idealAct_cancel` (cancellation of a nonzero ideal, by the Dedekind
  property `𝔞 ∣ (α)`).

On the proof path: the Deuring–Eichler count (`DeuringEichler.lean`) shows that every `𝒪_K`-stable right ideal of a maximal
order is `𝔞 · I₀` up to `K^×`, so the classes it meets are at most the class number of `K`.
-/

set_option autoImplicit false

open scoped Quaternion Pointwise
open QuaternionAlgebra NumberField QuadraticAlgebra

namespace RH.OggTheorem

variable {a b : ℚ} {p : ℕ}

/-- A square root `ω` of `−p` in `ℍ[ℚ, a, b]`. -/
structure Root (a b : ℚ) (p : ℕ) where
  root : ℍ[ℚ, a, b]
  sq : root * root = -(p : ℍ[ℚ, a, b])

namespace Root

variable (R : Root a b p)

/-- `Θ = ω` when `p ≢ 3 mod 4`, `(1 + ω)/2` when `p ≡ 3 mod 4`. -/
noncomputable def theta : ℍ[ℚ, a, b] := if p % 4 = 3 then (1 / 2 : ℚ) • (1 + R.root) else R.root

theorem natCast_eq_smul_one (n : ℕ) : (n : ℍ[ℚ, a, b]) = (n : ℚ) • (1 : ℍ[ℚ, a, b]) := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_one]

/-- `Θ² = tΘ − n`. -/
theorem theta_mul_self (hp4 : p % 4 = 1 ∨ p % 4 = 3) :
    R.theta * R.theta = (-(qn p : ℚ)) • (1 : ℍ[ℚ, a, b]) + (qt p : ℚ) • R.theta := by
  have hsq := R.sq
  rw [natCast_eq_smul_one] at hsq
  unfold theta
  by_cases h3 : p % 4 = 3
  · simp only [h3, if_true]
    have hqn : (qn p : ℚ) = ((p : ℚ) + 1) / 4 := by
      have h4 : 4 * ((p + 1) / 4) = p + 1 := Nat.mul_div_cancel' (by omega)
      have : (4 : ℚ) * (((p + 1) / 4 : ℕ) : ℚ) = (p : ℚ) + 1 := by exact_mod_cast h4
      simp only [qn, h3, if_true]
      linarith
    have hqt : (qt p : ℚ) = 1 := by simp [qt, h3]
    rw [hqn, hqt, smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hsq]
    module
  · have h1 : p % 4 = 1 := hp4.resolve_right h3
    simp only [h3, if_false]
    have hqn : (qn p : ℚ) = p := by simp [qn, h3]
    have hqt : (qt p : ℚ) = 0 := by simp [qt, h3]
    rw [hqn, hqt, hsq]
    module

variable [Fact p.Prime] [Fact (p % 4 = 1 ∨ p % 4 = 3)]

/-- The embedding `ℚ(√−p) → B`, `θ ↦ Θ`. -/
noncomputable def emb : qfield p →ₐ[ℚ] ℍ[ℚ, a, b] :=
  QuadraticAlgebra.lift ⟨R.theta, R.theta_mul_self Fact.out⟩

theorem emb_apply (z : qfield p) : R.emb z = z.re • (1 : ℍ[ℚ, a, b]) + z.im • R.theta :=
  QuadraticAlgebra.lift_apply_apply _ z

@[simp] theorem emb_omega : R.emb (ω : qfield p) = R.theta := by
  rw [emb_apply]
  simp

@[simp] theorem emb_natCast (n : ℕ) : R.emb (n : qfield p) = (n : ℍ[ℚ, a, b]) := map_natCast _ n

/-- `𝒪_K` in `B`. -/
noncomputable def embO (r : 𝓞 (qfield p)) : ℍ[ℚ, a, b] := R.emb (r : qfield p)

@[simp] theorem embO_mul (r s : 𝓞 (qfield p)) : R.embO (r * s) = R.embO r * R.embO s := by
  simp [embO]

@[simp] theorem embO_add (r s : 𝓞 (qfield p)) : R.embO (r + s) = R.embO r + R.embO s := by
  simp [embO]

@[simp] theorem embO_one : R.embO 1 = 1 := by simp [embO]

@[simp] theorem embO_intCast (c : ℤ) : R.embO (c : 𝓞 (qfield p)) = (c : ℍ[ℚ, a, b]) := by
  simp [embO]

@[simp] theorem embO_qθ : R.embO (qθ p) = R.theta := by
  simp [embO, coe_qθ]

theorem embO_add_mul_qθ (c d : ℤ) : R.embO ((c : 𝓞 (qfield p)) + d * qθ p) = (c : ℍ[ℚ, a, b]) + d * R.theta := by
  simp

theorem embO_comm (r s : 𝓞 (qfield p)) : R.embO r * R.embO s = R.embO s * R.embO r := by
  rw [← embO_mul, mul_comm, embO_mul]

/-! ## Stable lattices -/

/-- **`I` is an `𝒪_K`-lattice**: stable under left multiplication by `𝒪_K`. -/
def IsStable (I : Submodule ℤ ℍ[ℚ, a, b]) : Prop :=
  ∀ r : 𝓞 (qfield p), ∀ y ∈ I, R.embO r * y ∈ I

/-- Stability under `Θ` alone suffices: `𝒪_K = ℤ + ℤθ`. -/
theorem isStable_iff_theta (I : Submodule ℤ ℍ[ℚ, a, b]) :
    R.IsStable I ↔ ∀ y ∈ I, R.theta * y ∈ I := by
  constructor
  · intro h y hy
    have := h (qθ p) y hy
    rwa [embO_qθ] at this
  · intro h r y hy
    obtain ⟨c, d, rfl⟩ := exists_eq_add_mul_qθ p r
    rw [embO_add_mul_qθ, add_mul, mul_assoc]
    refine add_mem ?_ ?_
    · rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ hy
    · rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (h y hy)

/-! ## The action of the ideals of `𝒪_K` -/

/-- `𝔞 · I`: the lattice spanned by `α y`, `α ∈ 𝔞`, `y ∈ I`. -/
def idealAct (𝔞 : Ideal (𝓞 (qfield p))) (I : Submodule ℤ ℍ[ℚ, a, b]) : Submodule ℤ ℍ[ℚ, a, b] :=
  Submodule.span ℤ {z | ∃ α ∈ 𝔞, ∃ y ∈ I, z = R.embO α * y}

theorem mul_mem_idealAct {𝔞 : Ideal (𝓞 (qfield p))} {I : Submodule ℤ ℍ[ℚ, a, b]} {α : 𝓞 (qfield p)}
    (hα : α ∈ 𝔞) {y : ℍ[ℚ, a, b]} (hy : y ∈ I) : R.embO α * y ∈ R.idealAct 𝔞 I :=
  Submodule.subset_span ⟨α, hα, y, hy, rfl⟩

/-- `𝔞 · I ⊆ L` when every `α y` lies in `L`. -/
theorem idealAct_le {𝔞 : Ideal (𝓞 (qfield p))} {I L : Submodule ℤ ℍ[ℚ, a, b]}
    (h : ∀ α ∈ 𝔞, ∀ y ∈ I, R.embO α * y ∈ L) : R.idealAct 𝔞 I ≤ L := by
  rw [idealAct, Submodule.span_le]
  rintro _ ⟨α, hα, y, hy, rfl⟩
  exact h α hα y hy

/-- `r · (𝔞 · I) ⊆ (r𝔞) · I` for `r ∈ 𝒪_K`: the product with a fixed element. -/
theorem embO_mul_mem_idealAct {𝔞 : Ideal (𝓞 (qfield p))} {I : Submodule ℤ ℍ[ℚ, a, b]} {r : 𝓞 (qfield p)}
    {𝔟 : Ideal (𝓞 (qfield p))} (hr : ∀ α ∈ 𝔞, r * α ∈ 𝔟) {z : ℍ[ℚ, a, b]} (hz : z ∈ R.idealAct 𝔞 I) :
    R.embO r * z ∈ R.idealAct 𝔟 I := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, hα, y, hy, rfl⟩ := hx
    rw [← mul_assoc, ← embO_mul]
    exact R.mul_mem_idealAct (hr α hα) hy
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul n x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

/-- **`𝔞 · I` is an `𝒪_K`-lattice.** -/
theorem isStable_idealAct (𝔞 : Ideal (𝓞 (qfield p))) (I : Submodule ℤ ℍ[ℚ, a, b]) :
    R.IsStable (R.idealAct 𝔞 I) :=
  fun r _ hz => R.embO_mul_mem_idealAct (fun α hα => 𝔞.mul_mem_left r hα) hz

/-- **`(𝔞𝔟) · I = 𝔞 · (𝔟 · I)`.** -/
theorem idealAct_mul (𝔞 𝔟 : Ideal (𝓞 (qfield p))) (I : Submodule ℤ ℍ[ℚ, a, b]) :
    R.idealAct (𝔞 * 𝔟) I = R.idealAct 𝔞 (R.idealAct 𝔟 I) := by
  apply le_antisymm
  · apply R.idealAct_le
    intro γ hγ y hy
    refine Submodule.mul_induction_on hγ ?_ ?_
    · intro α hα β hβ
      rw [embO_mul, mul_assoc]
      exact R.mul_mem_idealAct hα (R.mul_mem_idealAct hβ hy)
    · intro x x' hx hx'
      rw [embO_add, add_mul]; exact add_mem hx hx'
  · apply R.idealAct_le
    intro α hα z hz
    exact R.embO_mul_mem_idealAct (fun β hβ => Ideal.mul_mem_mul hα hβ) hz

/-- **`𝒪_K · I = I`** for an `𝒪_K`-lattice. -/
theorem idealAct_top {I : Submodule ℤ ℍ[ℚ, a, b]} (hI : R.IsStable I) : R.idealAct ⊤ I = I := by
  apply le_antisymm
  · exact R.idealAct_le fun α _ y hy => hI α y hy
  · intro y hy
    have := R.mul_mem_idealAct (𝔞 := ⊤) (Submodule.mem_top (x := (1 : 𝓞 (qfield p)))) hy
    rwa [embO_one, one_mul] at this

/-- `𝔞 · I ⊆ I` for an `𝒪_K`-lattice. -/
theorem idealAct_le_self (𝔞 : Ideal (𝓞 (qfield p))) {I : Submodule ℤ ℍ[ℚ, a, b]} (hI : R.IsStable I) :
    R.idealAct 𝔞 I ≤ I :=
  R.idealAct_le fun α _ y hy => hI α y hy

/-- `𝔞 · I` is monotone in `I`. -/
theorem idealAct_mono (𝔞 : Ideal (𝓞 (qfield p))) {I J : Submodule ℤ ℍ[ℚ, a, b]} (h : I ≤ J) :
    R.idealAct 𝔞 I ≤ R.idealAct 𝔞 J :=
  R.idealAct_le fun _ hα _ hy => R.mul_mem_idealAct hα (h hy)

/-- **A principal ideal acts by left multiplication**: `(α) · I = α I` for an `𝒪_K`-lattice. -/
theorem idealAct_span_singleton (α : 𝓞 (qfield p)) {I : Submodule ℤ ℍ[ℚ, a, b]} (hI : R.IsStable I) :
    R.idealAct (Ideal.span {α}) I = R.embO α • I := by
  apply le_antisymm
  · apply R.idealAct_le
    intro γ hγ y hy
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hγ
    rw [mul_comm, embO_mul, mul_assoc]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (hI s y hy)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    exact R.mul_mem_idealAct (Ideal.mem_span_singleton_self α) hy

/-- **`(r, ℓ) · I = r I + ℓ I`** for an `𝒪_K`-lattice. -/
theorem idealAct_span_pair (r : 𝓞 (qfield p)) (ℓ : ℕ) {I : Submodule ℤ ℍ[ℚ, a, b]} (hI : R.IsStable I) :
    R.idealAct (Ideal.span {r, (ℓ : 𝓞 (qfield p))}) I = R.embO r • I ⊔ (ℓ : ℤ) • I := by
  apply le_antisymm
  · apply R.idealAct_le
    intro γ hγ y hy
    obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.1 hγ
    rw [embO_add, embO_mul, embO_mul, add_mul, mul_assoc, mul_assoc]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [← mul_assoc, embO_comm, mul_assoc]
      exact Submodule.smul_mem_pointwise_smul (R.embO s * y) (R.embO r) I (hI s y hy)
    · have hℓ : R.embO (ℓ : 𝓞 (qfield p)) = (ℓ : ℍ[ℚ, a, b]) := by
        simp [embO]
      rw [← mul_assoc, hℓ, ← Nat.cast_comm, mul_assoc]
      have hz : (ℓ : ℍ[ℚ, a, b]) * (R.embO t * y) = ((ℓ : ℤ) : ℤ) • (R.embO t * y) := by
        rw [zsmul_eq_mul]; push_cast; rfl
      rw [hz]
      exact Submodule.smul_mem_pointwise_smul _ _ _ (hI t y hy)
  · apply sup_le
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
      exact R.mul_mem_idealAct (Ideal.subset_span (Set.mem_insert r _)) hy
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
      have h1 : R.embO (ℓ : 𝓞 (qfield p)) * y = (ℓ : ℤ) • y := by
        have hℓ : R.embO (ℓ : 𝓞 (qfield p)) = (ℓ : ℍ[ℚ, a, b]) := by simp [embO]
        rw [hℓ, zsmul_eq_mul]; push_cast; rfl
      rw [← h1]
      exact R.mul_mem_idealAct (Ideal.subset_span (Set.mem_insert_of_mem r (Set.mem_singleton _))) hy

/-- Left multiplication by an element of `K` commutes with the action. -/
theorem idealAct_smul (𝔞 : Ideal (𝓞 (qfield p))) (κ : qfield p) (I : Submodule ℤ ℍ[ℚ, a, b]) :
    R.idealAct 𝔞 (R.emb κ • I) = R.emb κ • R.idealAct 𝔞 I := by
  apply le_antisymm
  · apply R.idealAct_le
    intro α hα z hz
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    have : R.embO α * (R.emb κ • y) = R.emb κ • (R.embO α * y) := by
      simp only [smul_eq_mul, embO, ← mul_assoc, ← map_mul, mul_comm]
    rw [this]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (R.mul_mem_idealAct hα hy)
  · have key : ∀ w ∈ R.idealAct 𝔞 I, R.emb κ • w ∈ R.idealAct 𝔞 (R.emb κ • I) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨α, hα, y, hy, rfl⟩ := hx
        have : R.emb κ • (R.embO α * y) = R.embO α * (R.emb κ • y) := by
          simp only [smul_eq_mul, embO, ← mul_assoc, ← map_mul, mul_comm]
        rw [this]
        exact R.mul_mem_idealAct hα (Submodule.smul_mem_pointwise_smul _ _ _ hy)
      | zero => rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
      | smul n x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
    intro z hz
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    exact key w hw

theorem isStable_smul (κ : qfield p) {I : Submodule ℤ ℍ[ℚ, a, b]} (hI : R.IsStable I) :
    R.IsStable (R.emb κ • I) := by
  intro r z hz
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
  have : R.embO r * (R.emb κ • y) = R.emb κ • (R.embO r * y) := by
    simp only [smul_eq_mul, embO, ← mul_assoc, ← map_mul, mul_comm]
  rw [this]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (hI r y hy)

/-- `κ • (κ⁻¹ • I) = I` for `κ ≠ 0`. -/
theorem emb_smul_emb_inv_smul {κ : qfield p} (hκ : κ ≠ 0) (I : Submodule ℤ ℍ[ℚ, a, b]) :
    R.emb κ • (R.emb κ⁻¹ • I) = I := by
  rw [smul_smul, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_smul]

/-- **Cancellation of a nonzero ideal.** If `𝔞 · J = 𝔞 · J'` for `𝒪_K`-lattices then `J = J'`: in a Dedekind domain
`𝔞 ∣ (α)` for `0 ≠ α ∈ 𝔞`, and `(α)` acts by the unit `α` of `B`. -/
theorem idealAct_cancel {𝔞 : Ideal (𝓞 (qfield p))} (h𝔞 : 𝔞 ≠ ⊥) {J J' : Submodule ℤ ℍ[ℚ, a, b]}
    (hJ : R.IsStable J) (hJ' : R.IsStable J') (h : R.idealAct 𝔞 J = R.idealAct 𝔞 J') : J = J' := by
  obtain ⟨α, hα, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
  obtain ⟨𝔠, h𝔠⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem 𝔞).2 hα)
  have key : R.embO α • J = R.embO α • J' := by
    rw [← R.idealAct_span_singleton α hJ, ← R.idealAct_span_singleton α hJ', h𝔠, mul_comm, R.idealAct_mul,
      R.idealAct_mul, h]
  have hα0' : (α : qfield p) ≠ 0 := by exact_mod_cast hα0
  have := congrArg (fun L => R.emb (α : qfield p)⁻¹ • L) key
  simp only [embO] at this
  rwa [smul_smul, smul_smul, ← map_mul, inv_mul_cancel₀ hα0', map_one, one_smul, one_smul] at this

end Root

end RH.OggTheorem
