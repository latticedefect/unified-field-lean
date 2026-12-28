import Vendor.Whole.Dec27.CMTorus.HodgeAllShapes
import Vendor.Whole.Dec27.CMTorus.CornerJoins

/-!
# The Néron–Severi lattice of `CMTorus` is the ring's intersection form on the `(1,1)` classes of `E × E`

`CMTorus` models `NS(E_τ × E_τ)` as `End ⊕ U` with the form `ns (|τ|²) (2 Re τ) 1` (`RH.CMTorus.ns`, `hodgeHyp_tau`,
`weil_tau`): an endomorphism `x₁τ + x₂` and two fibres `fib₁, fib₂`. `HodgeRing` models `H*(E × E)` as the exterior algebra
`Λ 2` on `α₀, β₀, α₁, β₁`, with the top class `pt = α₀β₀α₁β₁`.

The map `Φ τ` sends the fibres to `f₁ = α₀β₀`, `f₂ = α₁β₁`, the identity to `γ₁ = D₀₁` and `τ` to
`γ_τ = |τ|² α₀α₁ + 2 Re τ α₀β₁ + β₀β₁ = (2 Re τ · D₀₁ + S₀₁)/2`.

* **`Phi_mul`**: `Φ X · Φ Y = ns(X, Y) · pt`. The cup product of the ring is the intersection form of the lattice.
* **`Phi_mem_Hpq`**: every `Φ X` has type `(1,1)`; **`Phi_mem_Hdg`**: at a corner, `Φ` of a rational point is a divisor
  class.
* **`Hdg_one_eq_Phi`**: at a corner every divisor class of `E × E` is `Φ` of a rational point, so the ring's `Hdg¹` is the
  lattice `NS ⊗ ℚ`; **`Hdg_one_noncm_Phi`**: off the corners it is the part without `τ`, rank 3.
* **`ring_hodge_index`**: a class orthogonal to the ample `f₁ + f₂` has non-positive square in the ring (`hodgeHyp_tau`
  transported by `Phi_mul`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeRing

attribute [-instance] Classical.decEq Classical.propDecidable

open ExteriorAlgebra

/-- `α₀`, `β₀`, `α₁`, `β₁` in `Λ 2`. -/
abbrev a0 : Λ 2 := ι ℂ (α 2 0)
abbrev b0 : Λ 2 := ι ℂ (β 2 0)
abbrev a1 : Λ 2 := ι ℂ (α 2 1)
abbrev b1 : Λ 2 := ι ℂ (β 2 1)

/-- The point class of `E × E`. -/
def pt2 : Λ 2 := a0 * (b0 * (a1 * b1))

/-! ## Sorting products into `α₀ < β₀ < α₁ < β₁` -/

section Sorting

theorem sw (u v : M 2) (X : Λ 2) : ι ℂ u * (ι ℂ v * X) = -(ι ℂ v * (ι ℂ u * X)) := by
  rw [← mul_assoc, ← mul_assoc, ι_swap, neg_mul]
theorem sw' (u v : M 2) : ι ℂ u * ι ℂ v = -(ι ℂ v * ι ℂ u) := ι_swap 2 u v
theorem sq0 (u : M 2) (X : Λ 2) : ι ℂ u * (ι ℂ u * X) = 0 := by rw [← mul_assoc, ι_sq_zero, zero_mul]
theorem sq0' (u : M 2) : ι ℂ u * ι ℂ u = 0 := ι_sq_zero u

theorem s_b0a0 (X : Λ 2) : b0 * (a0 * X) = -(a0 * (b0 * X)) := sw _ _ X
theorem s_a1a0 (X : Λ 2) : a1 * (a0 * X) = -(a0 * (a1 * X)) := sw _ _ X
theorem s_a1b0 (X : Λ 2) : a1 * (b0 * X) = -(b0 * (a1 * X)) := sw _ _ X
theorem s_b1a0 (X : Λ 2) : b1 * (a0 * X) = -(a0 * (b1 * X)) := sw _ _ X
theorem s_b1b0 (X : Λ 2) : b1 * (b0 * X) = -(b0 * (b1 * X)) := sw _ _ X
theorem s_b1a1 (X : Λ 2) : b1 * (a1 * X) = -(a1 * (b1 * X)) := sw _ _ X
theorem t_b0a0 : b0 * a0 = -(a0 * b0) := sw' _ _
theorem t_a1a0 : a1 * a0 = -(a0 * a1) := sw' _ _
theorem t_a1b0 : a1 * b0 = -(b0 * a1) := sw' _ _
theorem t_b1a0 : b1 * a0 = -(a0 * b1) := sw' _ _
theorem t_b1b0 : b1 * b0 = -(b0 * b1) := sw' _ _
theorem t_b1a1 : b1 * a1 = -(a1 * b1) := sw' _ _
theorem z_a0 (X : Λ 2) : a0 * (a0 * X) = 0 := sq0 _ X
theorem z_b0 (X : Λ 2) : b0 * (b0 * X) = 0 := sq0 _ X
theorem z_a1 (X : Λ 2) : a1 * (a1 * X) = 0 := sq0 _ X
theorem z_b1 (X : Λ 2) : b1 * (b1 * X) = 0 := sq0 _ X
theorem y_a0 : a0 * a0 = 0 := sq0' _
theorem y_b0 : b0 * b0 = 0 := sq0' _
theorem y_a1 : a1 * a1 = 0 := sq0' _
theorem y_b1 : b1 * b1 = 0 := sq0' _

end Sorting

/-! ## The map -/

/-- The fibre classes. -/
def f₁ : Λ 2 := a0 * b0
def f₂ : Λ 2 := a1 * b1
/-- The class of the identity endomorphism (minus the fibres): `D₀₁`. -/
def γ₁ : Λ 2 := a0 * b1 + a1 * b0
/-- The class of `τ`: `|τ|² α₀α₁ + 2 Re τ α₀β₁ + β₀β₁`. -/
def γτ (τ : ℂ) : Λ 2 := (Complex.normSq τ : ℂ) • (a0 * a1) + ((2 * τ.re : ℝ) : ℂ) • (a0 * b1) + b0 * b1

/-- **`NS(E × E)` into the ring.** -/
def Phi (τ : ℂ) (X : RH.CMTorus.NS) : Λ 2 :=
  (X.1.1 : ℂ) • γτ τ + (X.1.2 : ℂ) • γ₁ + ((-X.2.1 : ℝ) : ℂ) • f₁ + (X.2.2 : ℂ) • f₂

/-- **The cup product of the ring is the intersection form of the lattice.** -/
theorem Phi_mul (τ : ℂ) (X Y : RH.CMTorus.NS) :
    Phi τ X * Phi τ Y = ((RH.CMTorus.ns (Complex.normSq τ) (2 * τ.re) 1 X Y : ℝ) : ℂ) • pt2 := by
  rw [RH.CMTorus.ns_apply, RH.CMTorus.endForm_apply]
  simp only [Phi, γτ, γ₁, f₁, f₂, pt2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc,
    s_b0a0, s_a1a0, s_a1b0, s_b1a0, s_b1b0, s_b1a1, t_a1b0, t_b1b0, t_b1a1,
    z_a0, z_b0, z_a1, y_b0, y_a1, y_b1, mul_neg, neg_mul, neg_neg, smul_neg, smul_zero, mul_zero,
    add_zero, zero_add, neg_zero]
  push_cast
  module

theorem pt2_eq_pointClass : pt2 = pointClass 2 := by
  rw [pt2, pointClass]
  simp [List.ofFn_succ, mul_assoc]

theorem pt2_ne_zero : pt2 ≠ 0 := by rw [pt2_eq_pointClass]; exact pointClass_ne_zero 2

theorem Phi_ample (τ : ℂ) : Phi τ (RH.CMTorus.fib₁ + RH.CMTorus.fib₂) = f₁ + f₂ := by
  simp [Phi, RH.CMTorus.fib₁, RH.CMTorus.fib₂]

/-- **The Hodge index in the ring**: a `(1,1)` class from the lattice orthogonal to the ample class `f₁ + f₂` has
non-positive square. -/
theorem ring_hodge_index (τ : ℂ) (X : RH.CMTorus.NS) (hX : Phi τ X * (f₁ + f₂) = 0) :
    ∃ c : ℝ, c ≤ 0 ∧ Phi τ X * Phi τ X = (c : ℂ) • pt2 := by
  have h1 := Phi_mul τ X (RH.CMTorus.fib₁ + RH.CMTorus.fib₂)
  rw [Phi_ample, hX] at h1
  have h2 : RH.CMTorus.ns (Complex.normSq τ) (2 * τ.re) 1 X (RH.CMTorus.fib₁ + RH.CMTorus.fib₂) = 0 := by
    have := (smul_eq_zero.1 h1.symm).resolve_right pt2_ne_zero
    exact_mod_cast this
  exact ⟨_, RH.CMTorus.HodgeLocus.hodgeHyp_tau τ X h2, Phi_mul τ X X⟩

/-! ## Type and rationality -/

theorem f₁_eq : f₁ = (2 : ℂ)⁻¹ • Dc 2 0 0 := by
  have : Dc 2 0 0 = (2 : ℂ) • f₁ := by
    rw [Dc, f₁, two_smul, ι_swap 2 (β 2 0) (α 2 0), sub_neg_eq_add]
  rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem f₂_eq : f₂ = (2 : ℂ)⁻¹ • Dc 2 1 1 := by
  have : Dc 2 1 1 = (2 : ℂ) • f₂ := by
    rw [Dc, f₂, two_smul, ι_swap 2 (β 2 1) (α 2 1), sub_neg_eq_add]
  rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem γ₁_eq : γ₁ = Dc 2 0 1 := by
  rw [γ₁, Dc, ι_swap 2 (β 2 0) (α 2 1), sub_neg_eq_add]

theorem γτ_eq (τ : ℂ) : γτ τ = ((τ.re : ℝ) : ℂ) • Dc 2 0 1 +
    (2 : ℂ)⁻¹ • Sc 2 (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) 0 1 := by
  have ht : τ + starRingEnd ℂ τ = ((2 * τ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp; ring
  have hd : τ * starRingEnd ℂ τ = ((Complex.normSq τ : ℝ) : ℂ) := Complex.mul_conj τ
  rw [ht, hd, γτ, Dc, Sc]
  simp only [a0, a1, b0, b1]
  push_cast
  module

theorem Phi_mem_Hpq {τ : ℂ} (hτ : τ.im ≠ 0) (X : RH.CMTorus.NS) : Phi τ X ∈ Hpq 2 τ 1 1 := by
  have hD : ∀ i j, Dc 2 i j ∈ Hpq 2 τ 1 1 := fun i j => Dc_mem_Hpq 2 hτ i j
  have hS := Sc_mem_Hpq 2 τ 0 1
  unfold Phi
  rw [γτ_eq, γ₁_eq, f₁_eq, f₂_eq]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (hD 0 1)) (Submodule.smul_mem _ _ hS))
  · exact Submodule.smul_mem _ _ (hD 0 1)
  · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hD 0 0))
  · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hD 1 1))

/-- A point of the lattice with rational coordinates. -/
def ratPt (r : ℚ × ℚ × ℚ × ℚ) : RH.CMTorus.NS := (((r.1 : ℝ), (r.2.1 : ℝ)), (r.2.2.1 : ℝ), (r.2.2.2 : ℝ))

theorem qmul_mem {k : ℕ} (c : ℚ) {x : Λ 2} (hx : x ∈ RatH 2 k) : ((c : ℝ) : ℂ) • x ∈ RatH 2 k := by
  rw [show ((c : ℝ) : ℂ) = ((c : ℚ) : ℂ) by push_cast; rfl, Rat.cast_smul_eq_qsmul]
  exact Submodule.smul_mem _ _ hx

/-- **At a corner, `Φ` of a rational point is a divisor class of `E × E`.** -/
theorem Phi_mem_Hdg {τ : ℂ} (hτ : τ.im ≠ 0) (hcm : RH.CMTorus.HodgeLocus.IsCM τ) (r : ℚ × ℚ × ℚ × ℚ) :
    Phi τ (ratPt r) ∈ Hdg 2 τ 1 := by
  refine ⟨?_, Phi_mem_Hpq hτ _⟩
  obtain ⟨t, d, ht, hd⟩ := cm_trace_norm hτ hcm
  have hre : ((2 * τ.re : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by
    rw [← show τ + starRingEnd ℂ τ = ((2 * τ.re : ℝ) : ℂ) by apply Complex.ext <;> simp; ring, ht]; push_cast; rfl
  have hns : ((Complex.normSq τ : ℝ) : ℂ) = ((d : ℝ) : ℂ) := by
    rw [← Complex.mul_conj τ, hd]; push_cast; rfl
  have hp : ∀ a b : Fin (2 + 2), ι ℂ (bas 2 a) * ι ℂ (bas 2 b) ∈ RatH 2 2 := prod_bas_mem 2
  have hγτ : γτ τ ∈ RatH 2 2 := by
    rw [γτ, hns, hre]
    exact add_mem (add_mem (qmul_mem d (hp _ _)) (qmul_mem t (hp _ _))) (hp _ _)
  have hγ₁ : γ₁ ∈ RatH 2 2 := add_mem (hp _ _) (hp _ _)
  unfold Phi ratPt
  simp only
  rw [show ((-(r.2.2.1 : ℝ) : ℝ) : ℂ) = (((-r.2.2.1 : ℚ) : ℝ) : ℂ) by push_cast; rfl]
  exact add_mem (add_mem (add_mem (qmul_mem _ hγτ) (qmul_mem _ hγ₁)) (qmul_mem _ (hp _ _))) (qmul_mem _ (hp _ _))

/-! ## The lattice is all of `Hdg¹` -/

theorem Dc_eq_Phi (τ : ℂ) (i j : Fin 2) :
    ∃ r : ℚ × ℚ × ℚ × ℚ, r.1 = 0 ∧ Dc 2 i j = Phi τ (ratPt r) := by
  fin_cases i <;> fin_cases j
  · refine ⟨(0, 0, -2, 0), rfl, ?_⟩
    simp only [Phi, ratPt]; push_cast; rw [f₁_eq]; simp
  · refine ⟨(0, 1, 0, 0), rfl, ?_⟩
    simp only [Phi, ratPt]; push_cast; rw [γ₁_eq]; simp
  · refine ⟨(0, 1, 0, 0), rfl, ?_⟩
    simp only [Phi, ratPt]; push_cast; rw [γ₁_eq, Dc_symm]; simp
  · refine ⟨(0, 0, 0, 2), rfl, ?_⟩
    simp only [Phi, ratPt]; push_cast; rw [f₂_eq]; simp

theorem Sc_eq_Phi {τ : ℂ} {t : ℚ} (ht : τ + starRingEnd ℂ τ = t) (i j : Fin 2) :
    ∃ r : ℚ × ℚ × ℚ × ℚ, Sc 2 (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) i j = Phi τ (ratPt r) := by
  have hre : (τ.re : ℂ) = ((t / 2 : ℚ) : ℂ) := by
    have := congrArg Complex.re ht
    simp at this
    have hr : τ.re = (t : ℝ) / 2 := by linarith
    rw [hr]; push_cast; ring
  have h01 : Sc 2 (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) 0 1 = Phi τ (ratPt (2, -t, 0, 0)) := by
    have e := γτ_eq τ
    simp only [Phi, ratPt]
    push_cast
    rw [e, γ₁_eq, hre]
    push_cast
    module
  have hii : ∀ i : Fin 2, Sc 2 (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) i i = 0 := by
    intro i
    have := Sc_anti (n := 2) (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) i i
    have h2 : (2 : ℂ) • Sc 2 (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) i i = 0 := by
      rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  fin_cases i <;> fin_cases j
  · exact ⟨0, by rw [hii]; simp [Phi, ratPt]⟩
  · exact ⟨_, h01⟩
  · refine ⟨(-2, t, 0, 0), ?_⟩
    show Sc 2 (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) 1 0 = _
    rw [Sc_anti, h01]
    simp only [Phi, ratPt]; push_cast; module
  · exact ⟨0, by rw [hii]; simp [Phi, ratPt]⟩

/-- **At a corner every divisor class of `E × E` is a rational combination of `Φ` of lattice points**: the ring's `Hdg¹` is
`NS ⊗ ℚ`. -/
theorem Hdg_one_eq_Phi {τ : ℂ} (hτ : τ.im ≠ 0) (hcm : RH.CMTorus.HodgeLocus.IsCM τ) :
    Hdg 2 τ 1 ⊆ (Submodule.span ℚ (Set.range fun r => Phi τ (ratPt r)) : Set (Λ 2)) := by
  intro x hx
  obtain ⟨t, d, ht, hd⟩ := cm_trace_norm hτ hcm
  have hx' := Hdg_one_subset_formClasses hτ hcm hx
  let T : Set (Λ 2) := Set.range (fun ij : Fin 2 × Fin 2 => Dc 2 ij.1 ij.2) ∪
    Set.range (fun ij : Fin 2 × Fin 2 => Sc 2 (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) ij.1 ij.2)
  have hTP : T ⊆ Set.range fun r => Phi τ (ratPt r) := by
    rintro _ (⟨ij, rfl⟩ | ⟨ij, rfl⟩)
    · obtain ⟨r, -, hr⟩ := Dc_eq_Phi τ ij.1 ij.2
      exact ⟨r, hr.symm⟩
    · obtain ⟨r, hr⟩ := Sc_eq_Phi ht ij.1 ij.2
      exact ⟨r, hr.symm⟩
  have hT : T ⊆ RatH 2 2 := fun y hy => by
    obtain ⟨r, rfl⟩ := hTP hy
    exact (Phi_mem_Hdg hτ hcm r).1
  have hxT : x ∈ Submodule.span ℂ T := by
    have h1 : x ∈ Submodule.span ℂ (H11 2 τ) := by simpa using Hpq_le_pow 2 τ 1 hx.2
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨ij, rfl⟩
    show ι ℂ (e 2 τ ij.1) * ι ℂ (eb 2 τ ij.2) ∈ Submodule.span ℂ T
    have e1 : ι ℂ (e 2 τ ij.1) * ι ℂ (eb 2 τ ij.2) =
        (1 / 2 : ℂ) • Sc 2 (τ + starRingEnd ℂ τ) (τ * starRingEnd ℂ τ) ij.1 ij.2 +
          ((τ - starRingEnd ℂ τ) / 2) • Dc 2 ij.1 ij.2 := by
      have hD : ((τ - starRingEnd ℂ τ) / 2) • Dc 2 ij.1 ij.2 =
          (1 / 2 : ℂ) • ((τ - starRingEnd ℂ τ) • Dc 2 ij.1 ij.2) := by
        rw [smul_smul]; congr 1; ring
      rw [hD, ← sum_pair, ← diff_pair]
      module
    rw [e1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨ij, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨ij, rfl⟩)))
  exact Submodule.span_mono hTP (descent 2 2 hT hxT hx.1)

/-- **Off the corners the divisor classes of `E × E` are `Φ` of the lattice points without `τ`**: rank 3. -/
theorem Hdg_one_noncm_Phi {τ : ℂ} (hτ : τ.im ≠ 0) (hcm : ¬ RH.CMTorus.HodgeLocus.IsCM τ) :
    Hdg 2 τ 1 ⊆ (Submodule.span ℚ (Set.range fun r : {r : ℚ × ℚ × ℚ × ℚ // r.1 = 0} => Phi τ (ratPt r.1)) :
      Set (Λ 2)) := by
  intro x hx
  refine Submodule.span_mono ?_ (Hdg_one_noncm hτ hcm hx)
  rintro _ ⟨ij, rfl⟩
  obtain ⟨r, hr0, hr⟩ := Dc_eq_Phi τ ij.1 ij.2
  exact ⟨⟨r, hr0⟩, hr.symm⟩

end RH.CMTorus.HodgeRing
