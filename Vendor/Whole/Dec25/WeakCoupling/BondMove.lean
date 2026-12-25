import Vendor.Whole.Dec25.WeakCoupling.BlockCheck
import Vendor.Whole.Dec23.OneBox.OneBox

/-!
# Bond moving does not decrease the partition function

`X` is a finite set of sites with four shifts. Each plaquette `(x, p)`, `p` one of the six planes, carries the weight `w^θ(x, p)`, `θ` a number;
`partW ω sh θ` is the partition function.

* **`partW_le_of_average`**: if the average of `θ` over a finite set of symmetries of the lattice is `1` at every plaquette, then the partition
  function with the weight `w` on every plaquette is **at most** the one with the weights `w^θ`. Proof: `∏ w` is the geometric mean of the
  products with the moved weights, so it is at most their arithmetic mean, and the moved products have one integral by symmetry.
  No reflection positivity is used, and the weight is any `PlaqWeight 2`.
* `Dbl Y`: the lattice `Y` with every link cut in two; `move`: the exponent of the Migdal–Kadanoff move of scale `2` in four dimensions, `4` on
  the plaquettes of the two-dimensional faces of `Y` and `0` on all others.
* **`bondMove_le`**: `partW ω (doubled) 1 ≤ partW ω (doubled) move`: **bond moving does not decrease the partition function.**
* The direction, tested: `sq_mean_lt` is the strict inequality for two free plaquettes, `(∫ w)² < ∫ w² · ∫ 1`, for any weight that is not
  constant (Wilson's at `β > 0`: `sq_mean_lt_wilson`), so the reverse inequality is false there. `partW_one_wilson`: with `θ = 1` and Wilson's
  weight `partW` is the tree's `siteZ`.

This bounds one partition function. It gives no bound of a gap (`D_sandwich_sharp` in ym_gap's `BondMoving.lean` says why).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.OneBox

/-- The six planes. -/
abbrev Plane : Type := {p : Fin 4 × Fin 4 // p.1 < p.2}

section general

variable {X : Type} [Fintype X] (ω : PlaqWeight 2) (sh : Fin 4 → X → X)

/-- The product of the weights `w^θ` over the plaquettes. -/
def prodW (θ : X → Plane → ℕ) (U : X → Fin 4 → SUN 2) : ℝ :=
  ∏ x : X, ∏ p : Plane, ω.w (plaq4 sh U x p.1.1 p.1.2) ^ θ x p

/-- Product Haar measure on the links. -/
abbrev linkM (X : Type) [Fintype X] : Measure (X → Fin 4 → SUN 2) :=
  Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar 2

/-- **The partition function with the weight `w^θ(x, p)` on the plaquette `(x, p)`.** -/
def partW (θ : X → Plane → ℕ) : ℝ := ∫ U, prodW ω sh θ U ∂linkM X

theorem continuous_prodW (θ : X → Plane → ℕ) : Continuous (prodW ω sh θ) := by
  unfold prodW plaq4
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun p _ => (ω.cont.comp ?_).pow _
  fun_prop

theorem prodW_pos (θ : X → Plane → ℕ) (U : X → Fin 4 → SUN 2) : 0 < prodW ω sh θ U :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => pow_pos (ω.w_pos _) _

theorem integrable_prodW (θ : X → Plane → ℕ) : Integrable (prodW ω sh θ) (linkM X) :=
  (continuous_prodW ω sh θ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A symmetry of the lattice does not change the partition function. -/
theorem partW_translate (θ : X → Plane → ℕ) (T : X ≃ X) (hT : ∀ μ x, T (sh μ x) = sh μ (T x)) :
    partW ω sh (fun x p => θ (T x) p) = partW ω sh θ := by
  have m : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : X => Fin 4 → SUN 2) T).symm (linkM X) (linkM X) :=
    (measurePreserving_piCongrLeft (fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar 2) T).symm _
  unfold partW
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : X => Fin 4 → SUN 2) T).symm)]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show prodW ω sh (fun x p => θ (T x) p) (fun x μ => V (T x) μ) = prodW ω sh θ V
  refine Eq.trans (Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun p _ => ?_)
    (Equiv.prod_comp T fun x => ∏ p : Plane, ω.w (plaq4 sh V x p.1.1 p.1.2) ^ θ x p)
  simp only [plaq4, hT]

/-- **Moving weights with average `1` over a set of symmetries does not decrease the partition function.** -/
theorem partW_le_of_average {G : Type} [Fintype G] [Nonempty G] (T : G → (X ≃ X)) (hT : ∀ g μ x, T g (sh μ x) = sh μ (T g x))
    (θ : X → Plane → ℕ) (hθ : ∀ x p, ∑ g, θ (T g x) p = Fintype.card G) : partW ω sh (fun _ _ => 1) ≤ partW ω sh θ := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ U, prodW ω sh (fun _ _ => 1) U ≤ ∑ g : G, (Fintype.card G : ℝ)⁻¹ * prodW ω sh (fun x p => θ (T g x) p) U := fun U => by
    have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : G => (Fintype.card G : ℝ)⁻¹)
      (fun g => prodW ω sh (fun x p => θ (T g x) p) U) (fun _ _ => (inv_pos.2 hn).le)
      (by simp [hn.ne']) (fun g _ => (prodW_pos ω sh _ U).le)
    refine le_trans (le_of_eq ?_) h1
    rw [Real.finsetProd_rpow _ _ fun g _ => (prodW_pos ω sh _ U).le]
    have h2 : ∏ g : G, prodW ω sh (fun x p => θ (T g x) p) U = prodW ω sh (fun _ _ => 1) U ^ Fintype.card G := by
      unfold prodW
      rw [Finset.prod_comm, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [Finset.prod_comm, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Finset.prod_pow_eq_pow_sum, hθ, pow_one]
    rw [h2, Real.pow_rpow_inv_natCast (prodW_pos ω sh _ U).le Fintype.card_ne_zero]
  have hi : ∀ g : G, Integrable (fun U => (Fintype.card G : ℝ)⁻¹ * prodW ω sh (fun x p => θ (T g x) p) U) (linkM X) := fun g =>
    (integrable_prodW ω sh _).const_mul _
  calc partW ω sh (fun _ _ => 1) ≤ ∫ U, ∑ g : G, (Fintype.card G : ℝ)⁻¹ * prodW ω sh (fun x p => θ (T g x) p) U ∂linkM X :=
        integral_mono (integrable_prodW ω sh _) (integrable_finsetSum _ fun g _ => hi g) hpt
    _ = ∑ g : G, (Fintype.card G : ℝ)⁻¹ * partW ω sh θ := by
        rw [integral_finsetSum _ fun g _ => hi g]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [integral_const_mul, ← partW_translate ω sh θ (T g) (hT g)]
        rfl
    _ = partW ω sh θ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

/-- With Wilson's weight on every plaquette it is the tree's partition function. -/
theorem partW_one_wilson {β : ℝ} (hβ : 0 ≤ β) : partW (wilson 2 hβ) sh (fun _ _ => 1) = siteZ 2 sh β := by
  unfold partW siteZ
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show prodW (wilson 2 hβ) sh (fun _ _ => 1) U = Real.exp (-(β * act4 sh U))
  unfold prodW act4
  have h : ∀ x : X, ∏ p : Plane, (wilson 2 hβ).w (plaq4 sh U x p.1.1 p.1.2) ^ 1 =
      Real.exp (-(β * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
        RH.TransferOperator.plaq 2 (plaq4 sh U x μ ν))) := fun x => by
    have h1 : ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), RH.TransferOperator.plaq 2 (plaq4 sh U x μ ν) =
        ∑ p : Plane, RH.TransferOperator.plaq 2 (plaq4 sh U x p.1.1 p.1.2) := by
      simp only [Finset.sum_filter]
      rw [← Fintype.sum_prod_type' (f := fun μ ν : Fin 4 => if μ < ν then RH.TransferOperator.plaq 2 (plaq4 sh U x μ ν) else 0),
        ← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) _)
    rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => by rw [pow_one]; rfl
  simp only [h, ← Real.exp_sum]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]

end general

/-! ## The doubled lattice -/

/-- The sites of the lattice `Y` with every link cut in two: a site of `Y` and a corner of the cube of side two. -/
abbrev Dbl (Y : Type) : Type := Y × (Fin 4 → Bool)

section doubled

variable {Y : Type} (s : Fin 4 → Equiv.Perm Y)

/-- One step in the direction `μ`. -/
def dstep (μ : Fin 4) (x : Dbl Y) : Dbl Y := (if x.2 μ then s μ x.1 else x.1, Function.update x.2 μ (!x.2 μ))

/-- One step as a permutation. -/
def dperm (μ : Fin 4) : Equiv.Perm (Dbl Y) where
  toFun := dstep s μ
  invFun x := (if x.2 μ then x.1 else (s μ).symm x.1, Function.update x.2 μ (!x.2 μ))
  left_inv x := by
    obtain ⟨y, ε⟩ := x
    cases h : ε μ <;> simp [dstep, h]
  right_inv x := by
    obtain ⟨y, ε⟩ := x
    cases h : ε μ <;> simp [dstep, h]

theorem dstep_comm (hs : ∀ μ ν y, s μ (s ν y) = s ν (s μ y)) (μ ν : Fin 4) (x : Dbl Y) :
    dstep s μ (dstep s ν x) = dstep s ν (dstep s μ x) := by
  by_cases h : μ = ν
  · rw [h]
  · obtain ⟨y, ε⟩ := x
    refine Prod.ext ?_ ?_
    · simp only [dstep, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
      cases ε μ <;> cases ε ν <;> simp [hs μ ν]
    · simp only [dstep, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
      exact (Function.update_comm h _ _ _).symm

/-- The translation by a corner of the cube. -/
def corner (δ : Fin 4 → Bool) : Equiv.Perm (Dbl Y) :=
  (if δ 0 then dperm s 0 else 1) * ((if δ 1 then dperm s 1 else 1) * ((if δ 2 then dperm s 2 else 1) * (if δ 3 then dperm s 3 else 1)))

theorem opt_comm (hs : ∀ μ ν y, s μ (s ν y) = s ν (s μ y)) (b : Bool) (μ ν : Fin 4) (x : Dbl Y) :
    (if b then dperm s ν else 1) (dstep s μ x) = dstep s μ ((if b then dperm s ν else 1) x) := by
  cases b
  · rfl
  · exact dstep_comm s hs ν μ x

theorem corner_comm (hs : ∀ μ ν y, s μ (s ν y) = s ν (s μ y)) (δ : Fin 4 → Bool) (μ : Fin 4) (x : Dbl Y) :
    corner s δ (dstep s μ x) = dstep s μ (corner s δ x) := by
  unfold corner
  simp only [Equiv.Perm.mul_apply, opt_comm s hs]

theorem opt_snd (b : Bool) (ν : Fin 4) (x : Dbl Y) (ρ : Fin 4) :
    ((if b then dperm s ν else 1) x).2 ρ = if ρ = ν then xor (x.2 ρ) b else x.2 ρ := by
  cases b
  · by_cases h : ρ = ν <;> simp [h]
  · show Function.update x.2 ν (!x.2 ν) ρ = _
    by_cases h : ρ = ν
    · subst h; simp
    · simp [h]

theorem corner_snd (δ : Fin 4 → Bool) (x : Dbl Y) : (corner s δ x).2 = fun ρ => xor (x.2 ρ) (δ ρ) := by
  funext ρ
  unfold corner
  simp only [Equiv.Perm.mul_apply, opt_snd]
  fin_cases ρ <;> simp

/-- The exponents of the move: `4` on the plaquettes in the faces of `Y`, `0` on the others. -/
def moveC (ε : Fin 4 → Bool) (p : Plane) : ℕ := if ∀ ρ, ρ ≠ p.1.1 → ρ ≠ p.1.2 → ε ρ = false then 4 else 0

def move (x : Dbl Y) (p : Plane) : ℕ := moveC x.2 p

theorem sum_moveC (p : Plane) : ∑ ε : Fin 4 → Bool, moveC ε p = 16 := by
  revert p; decide

theorem sum_move (x : Dbl Y) (p : Plane) : ∑ δ : Fin 4 → Bool, move (corner s δ x) p = Fintype.card (Fin 4 → Bool) := by
  have hinv : Function.Involutive fun δ : Fin 4 → Bool => fun ρ => xor (x.2 ρ) (δ ρ) := fun δ => by
    funext ρ; simp
  simp only [move, corner_snd]
  have h : ∑ δ : Fin 4 → Bool, moveC (fun ρ => xor (x.2 ρ) (δ ρ)) p = ∑ ε : Fin 4 → Bool, moveC ε p :=
    Equiv.sum_comp (hinv.toPerm _) fun ε => moveC ε p
  rw [h, sum_moveC]
  simp

/-- **Bond moving does not decrease the partition function**: the doubled lattice with the weight `w` on every plaquette, against the one with
the weight `w⁴` on the plaquettes in the faces of `Y` and `1` on all others. -/
theorem bondMove_le [Fintype Y] (ω : PlaqWeight 2) (hs : ∀ μ ν y, s μ (s ν y) = s ν (s μ y)) :
    partW ω (dstep s) (fun _ _ => 1) ≤ partW ω (dstep s) move :=
  partW_le_of_average ω (dstep s) (corner s) (fun δ μ x => corner_comm s hs δ μ x) move fun x p => sum_move s x p

end doubled

/-! ## The direction -/

/-- **The direction, on two free plaquettes**: the product of two means is strictly below the mean of the square, for a weight that is not
constant. -/
theorem sq_mean_lt {ω : PlaqWeight 2} (h : ¬ ∀ x y, ω.w x = ω.w y) :
    (∫ g, ω.w g ∂sunHaar 2) ^ 2 < ∫ g, ω.w g ^ 2 ∂sunHaar 2 := by
  set m := ∫ g, ω.w g ∂sunHaar 2 with hm
  have i1 : Integrable (fun g => ω.w g ^ 2) (sunHaar 2) := int_c (ω.cont.pow 2)
  have i2 : Integrable (fun g => 2 * m * ω.w g) (sunHaar 2) := int_c (continuous_const.mul ω.cont)
  have i3 : Integrable (fun g => ω.w g ^ 2 - 2 * m * ω.w g) (sunHaar 2) := i1.sub i2
  have c : Continuous fun g => (ω.w g - m) ^ 2 := (ω.cont.sub continuous_const).pow 2
  have e : ∫ g, (ω.w g - m) ^ 2 ∂sunHaar 2 = ∫ g, ω.w g ^ 2 ∂sunHaar 2 - m ^ 2 := by
    have e1 : ∀ g, (ω.w g - m) ^ 2 = ω.w g ^ 2 - 2 * m * ω.w g + m ^ 2 := fun g => by ring
    simp only [e1]
    rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, ← hm]
    simp; ring
  have h0 : 0 ≤ ∫ g, (ω.w g - m) ^ 2 ∂sunHaar 2 := integral_nonneg fun g => sq_nonneg _
  refine lt_of_le_of_ne (by linarith) fun heq => h fun x y => ?_
  have h1 : ∫ g, (ω.w g - m) ^ 2 ∂sunHaar 2 = 0 := by linarith
  have h2 := (Continuous.ae_eq_iff_eq (sunHaar 2) c continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun g => sq_nonneg _) (int_c c)).1 h1)
  have h3 : ∀ g, ω.w g = m := fun g => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h2 g))
  rw [h3, h3]

theorem sq_mean_lt_wilson {β : ℝ} (hβ : 0 < β) :
    (∫ g, (wilson 2 hβ.le).w g ∂sunHaar 2) ^ 2 < ∫ g, (wilson 2 hβ.le).w g ^ 2 ∂sunHaar 2 :=
  sq_mean_lt (mkIter_not_const hβ 0)

end RH.WeakCoupling

#print axioms RH.WeakCoupling.partW_le_of_average
#print axioms RH.WeakCoupling.bondMove_le
#print axioms RH.WeakCoupling.partW_one_wilson
#print axioms RH.WeakCoupling.sq_mean_lt
#print axioms RH.WeakCoupling.sq_mean_lt_wilson
