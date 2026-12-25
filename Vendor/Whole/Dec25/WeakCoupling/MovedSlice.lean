import Vendor.Whole.Dec25.WeakCoupling.PullRatio
import Vendor.Whole.Dec25.WeakCoupling.OneStep
import Vendor.Whole.Dec25.WeakCoupling.TorusBlock
import Vendor.Whole.Dec25.WeakCoupling.TimeDecimation

/-!
# The bond-moved theory on the slices of the fine lattice, over two time steps

The slice has the sites `(ℤ/2m)³`. The weights are those of `RH.WeakCoupling.move`: a plaquette carries `w⁴` when its coordinates across
its own plane are even, and `1` when not. Over the two time steps `t = 0 → 1 → 2`:
* the spatial plaquettes of the slices `t = 0` and `t = 2` with even third coordinate carry `w⁴` (half to each step), those of the slice
  `t = 1` carry `1`;
* the time plaquettes in the direction `i` at the sites with the two other coordinates even carry `w⁴` in both steps, the others `1`.

`movedK ω m` is the kernel of these two steps, the time links and the slice between integrated out, and `movedT ω m` its operator on the same
space `L²` of the slice as `transferW ω (2m)`.

* `movedK_eq`: `movedK ω m (U, V) = a(U) · kernelW (mkStep ω) m (J U, J V) · a(V)`, `J` the product of the two halves of each coarse link.
* **`moved_hasRatio_iff`**: for `0 ≤ r < 1`, `HasRatio (movedT ω m) r ↔ HasRatio (transferW (mkStep ω) m) r`: two steps of the bond-moved
  theory on the fine slices have the ratio of one step of the blocked theory on the coarse slices, with no loss.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.TransferOperator

/-! ## A slice with an exponent on every plaquette -/

section general

variable {X : Type} [Fintype X] (ω : PlaqWeight 2) (sh : Fin 3 → X → X)

/-- Haar measure on the links of a slice. -/
abbrev sliceM (X : Type) [Fintype X] : Measure (X → Fin 3 → SUN 2) := Measure.pi fun _ : X => Measure.pi fun _ : Fin 3 => sunHaar 2

/-- Haar measure on the time links of a slice. -/
abbrev siteM (X : Type) [Fintype X] : Measure (X → SUN 2) := Measure.pi fun _ : X => sunHaar 2

/-- The holonomy of the spatial plaquette at `x` in the plane `j`. -/
def spH (U : X → Fin 3 → SUN 2) (x : X) (j : Fin 3) : SUN 2 :=
  U x (pl1 j) * U (sh (pl1 j) x) (pl2 j) * (U (sh (pl2 j) x) (pl1 j))⁻¹ * (U x (pl2 j))⁻¹

/-- The spatial plaquettes of a slice with the weights `w^θ`. -/
def spaceE (θ : X → Fin 3 → ℕ) (U : X → Fin 3 → SUN 2) : ℝ := ∏ x : X, ∏ j : Fin 3, ω.w (spH sh U x j) ^ θ x j

/-- The time plaquettes between two slices with the weights `w^τ`. -/
def timeE (τ : X → Fin 3 → ℕ) (U : X → Fin 3 → SUN 2) (W : X → SUN 2) (V : X → Fin 3 → SUN 2) : ℝ :=
  ∏ x : X, ∏ i : Fin 3, ω.w (W x * V x i * (W (sh i x))⁻¹ * (U x i)⁻¹) ^ τ x i

/-- The time links integrated out. -/
def linkE (τ : X → Fin 3 → ℕ) (U V : X → Fin 3 → SUN 2) : ℝ := ∫ W, timeE ω sh τ U W V ∂siteM X

/-- Two time steps with no spatial plaquettes on the slice between. -/
def twoE (τ : X → Fin 3 → ℕ) (U V : X → Fin 3 → SUN 2) : ℝ := ∫ Z, linkE ω sh τ U Z * linkE ω sh τ Z V ∂sliceM X

theorem continuous_spaceE (θ : X → Fin 3 → ℕ) : Continuous (spaceE ω sh θ) := by
  unfold spaceE spH
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun j _ => (ω.cont.comp ?_).pow _
  fun_prop

theorem spaceE_pos (θ : X → Fin 3 → ℕ) (U : X → Fin 3 → SUN 2) : 0 < spaceE ω sh θ U :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => pow_pos (ω.w_pos _) _

/-- Relabelling the sites. -/
theorem spaceE_relabel {Y : Type} [Fintype Y] (shY : Fin 3 → Y → Y) (e : Y ≃ X) (h : ∀ i y, e (shY i y) = sh i (e y)) (θ : X → Fin 3 → ℕ)
    (U : X → Fin 3 → SUN 2) : spaceE ω sh θ U = spaceE ω shY (fun y => θ (e y)) fun y => U (e y) := by
  unfold spaceE
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [spH, h]

theorem linkE_relabel {Y : Type} [Fintype Y] (shY : Fin 3 → Y → Y) (e : Y ≃ X) (h : ∀ i y, e (shY i y) = sh i (e y)) (τ : X → Fin 3 → ℕ)
    (U V : X → Fin 3 → SUN 2) : linkE ω sh τ U V = linkE ω shY (fun y => τ (e y)) (fun y => U (e y)) fun y => V (e y) := by
  have m : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : X => SUN 2) e).symm (siteM X) (siteM Y) :=
    (measurePreserving_piCongrLeft (fun _ : X => sunHaar 2) e).symm _
  unfold linkE
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : X => SUN 2) e).symm)]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  show timeE ω sh τ U W V = timeE ω shY (fun y => τ (e y)) (fun y => U (e y)) (fun y => W (e y)) fun y => V (e y)
  unfold timeE
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun i _ => ?_
  simp only [h]

theorem slice_relabel {Y : Type} [Fintype Y] (e : Y ≃ X) (F : (Y → Fin 3 → SUN 2) → ℝ) :
    ∫ Z, F (fun y => Z (e y)) ∂sliceM X = ∫ Z, F Z ∂sliceM Y := by
  have m : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : X => Fin 3 → SUN 2) e).symm (sliceM X) (sliceM Y) :=
    (measurePreserving_piCongrLeft (fun _ : X => Measure.pi fun _ : Fin 3 => sunHaar 2) e).symm _
  exact m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : X => Fin 3 → SUN 2) e).symm) F

theorem twoE_relabel {Y : Type} [Fintype Y] (shY : Fin 3 → Y → Y) (e : Y ≃ X) (h : ∀ i y, e (shY i y) = sh i (e y)) (τ : X → Fin 3 → ℕ)
    (U V : X → Fin 3 → SUN 2) : twoE ω sh τ U V = twoE ω shY (fun y => τ (e y)) (fun y => U (e y)) fun y => V (e y) := by
  unfold twoE
  rw [← slice_relabel e]
  refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
  simp only []
  rw [linkE_relabel ω sh shY e h τ U Z, linkE_relabel ω sh shY e h τ Z V]

end general

/-! ## The doubled slice -/

/-- A site of the coarse slice and a corner of the cube. -/
abbrev Dbl3 (Y : Type) : Type := Y × (Fin 3 → Bool)

/-- The corner next to the origin in the direction `i`. -/
def c1 (i : Fin 3) : Fin 3 → Bool := fun ρ => decide (ρ = i)

/-- The corner across the plane `j`. -/
def c2 (j : Fin 3) : Fin 3 → Bool := fun ρ => decide (ρ = pl1 j ∨ ρ = pl2 j)

/-- `4` on the spatial plaquettes in the faces of the coarse slice, `0` on the others. -/
def θc (ε : Fin 3 → Bool) (j : Fin 3) : ℕ := if ∀ ρ, ρ ≠ pl1 j → ρ ≠ pl2 j → ε ρ = false then 4 else 0

/-- `4` on the time plaquettes over the links of the coarse slice, `0` on the others. -/
def τc (ε : Fin 3 → Bool) (i : Fin 3) : ℕ := if ∀ ρ, ρ ≠ i → ε ρ = false then 4 else 0

/-- The four links inside a face. -/
def in4 (j : Fin 3) : Fin 4 → (Fin 3 → Bool) × Fin 3 := ![(c1 (pl1 j), pl2 j), (c1 (pl2 j), pl1 j), (c2 j, pl1 j), (c2 j, pl2 j)]

theorem in4_inj : Function.Injective fun q : Fin 3 × Fin 4 => in4 q.1 q.2 := by
  intro q q' h; revert q q'; decide

theorem in4_ne_zero (j : Fin 3) (k : Fin 4) (i : Fin 3) : in4 j k ≠ (fun _ => false, i) := by revert j k i; decide

theorem in4_ne_one (j : Fin 3) (k : Fin 4) (i : Fin 3) : in4 j k ≠ (c1 i, i) := by revert j k i; decide

theorem sets3 (j : Fin 3) : (Finset.univ.filter fun ε : Fin 3 → Bool => ∀ ρ, ρ ≠ pl1 j → ρ ≠ pl2 j → ε ρ = false) =
      {fun _ => false, c1 (pl1 j), c1 (pl2 j), c2 j} ∧
    (fun _ => false) ∉ ({c1 (pl1 j), c1 (pl2 j), c2 j} : Finset (Fin 3 → Bool)) ∧
    c1 (pl1 j) ∉ ({c1 (pl2 j), c2 j} : Finset (Fin 3 → Bool)) ∧ c1 (pl2 j) ∉ ({c2 j} : Finset (Fin 3 → Bool)) := by
  revert j; decide

theorem sets1 (i : Fin 3) : (Finset.univ.filter fun ε : Fin 3 → Bool => ∀ ρ, ρ ≠ i → ε ρ = false) = {fun _ => false, c1 i} ∧
    (fun _ => false) ∉ ({c1 i} : Finset (Fin 3 → Bool)) := by
  revert i; decide

theorem steps3 (j : Fin 3) :
    Function.update (fun _ => false) (pl1 j) true = c1 (pl1 j) ∧ Function.update (fun _ => false) (pl2 j) true = c1 (pl2 j) ∧
    (c1 (pl1 j) (pl1 j) = true ∧ Function.update (c1 (pl1 j)) (pl1 j) false = fun _ => false) ∧
    (c1 (pl1 j) (pl2 j) = false ∧ Function.update (c1 (pl1 j)) (pl2 j) true = c2 j) ∧
    (c1 (pl2 j) (pl1 j) = false ∧ Function.update (c1 (pl2 j)) (pl1 j) true = c2 j) ∧
    (c1 (pl2 j) (pl2 j) = true ∧ Function.update (c1 (pl2 j)) (pl2 j) false = fun _ => false) ∧
    (c2 j (pl1 j) = true ∧ Function.update (c2 j) (pl1 j) false = c1 (pl2 j)) ∧
    (c2 j (pl2 j) = true ∧ Function.update (c2 j) (pl2 j) false = c1 (pl1 j)) := by
  revert j; decide

theorem steps1 (i : Fin 3) : Function.update (fun _ => false) i true = c1 i ∧ c1 i i = true ∧
    Function.update (c1 i) i false = fun _ => false := by
  revert i; decide

section doubled

variable {Y : Type} [Fintype Y] (s : Fin 3 → Y → Y)

/-- One step on the doubled slice. -/
def step3 (i : Fin 3) (x : Dbl3 Y) : Dbl3 Y := (if x.2 i then s i x.1 else x.1, Function.update x.2 i (!x.2 i))

theorem st0 (i : Fin 3) (y : Y) (ε ε' : Fin 3 → Bool) (h0 : ε i = false) (h : Function.update ε i true = ε') :
    step3 s i (y, ε) = (y, ε') := by simp [step3, h0, h]

theorem st1 (i : Fin 3) (y : Y) (ε ε' : Fin 3 → Bool) (h0 : ε i = true) (h : Function.update ε i false = ε') :
    step3 s i (y, ε) = (s i y, ε') := by simp [step3, h0, h]

/-- The coarse link from its two halves. -/
def join3 (U : Dbl3 Y → Fin 3 → SUN 2) : Y → Fin 3 → SUN 2 := fun y i => U (y, fun _ => false) i * U (y, c1 i) i

theorem prod_corners3 (j : Fin 3) (f : (Fin 3 → Bool) → ℝ) :
    ∏ ε : Fin 3 → Bool, f ε ^ θc ε j = (f (fun _ => false) ^ 4 * f (c1 (pl1 j)) ^ 4) * (f (c1 (pl2 j)) ^ 4 * f (c2 j) ^ 4) := by
  obtain ⟨h, n1, n2, n3⟩ := sets3 j
  have h1 : ∀ ε, f ε ^ θc ε j = if (∀ ρ, ρ ≠ pl1 j → ρ ≠ pl2 j → ε ρ = false) then f ε ^ 4 else 1 := fun ε => by
    unfold θc; split_ifs <;> simp
  simp only [h1]
  rw [← Finset.prod_filter, h, Finset.prod_insert n1, Finset.prod_insert n2, Finset.prod_insert n3, Finset.prod_singleton]
  ring

theorem prod_ends (i : Fin 3) (f : (Fin 3 → Bool) → ℝ) :
    ∏ ε : Fin 3 → Bool, f ε ^ τc ε i = f (fun _ => false) ^ 4 * f (c1 i) ^ 4 := by
  obtain ⟨h, n1⟩ := sets1 i
  have h1 : ∀ ε, f ε ^ τc ε i = if (∀ ρ, ρ ≠ i → ε ρ = false) then f ε ^ 4 else 1 := fun ε => by unfold τc; split_ifs <;> simp
  simp only [h1]
  rw [← Finset.prod_filter, h, Finset.prod_insert n1, Finset.prod_singleton]

/-- The four small faces of the coarse face `(y, j)`. -/
theorem quad3 (ω : PlaqWeight 2) (U : Dbl3 Y × Fin 3 → SUN 2) (y : Y) (j : Fin 3) :
    ∏ ε : Fin 3 → Bool, ω.w (spH (step3 s) (fun x i => U (x, i)) (y, ε) j) ^ θc ε j =
      quad (powW ω) (U ((y, fun _ => false), pl1 j)) (U ((y, c1 (pl1 j)), pl1 j))
        (U ((s (pl1 j) y, fun _ => false), pl2 j)) (U ((s (pl1 j) y, c1 (pl2 j)), pl2 j))
        (U ((s (pl2 j) y, fun _ => false), pl1 j)) (U ((s (pl2 j) y, c1 (pl1 j)), pl1 j))
        (U ((y, fun _ => false), pl2 j)) (U ((y, c1 (pl2 j)), pl2 j)) (fun k => U ((y, (in4 j k).1), (in4 j k).2)) := by
  rw [prod_corners3 j fun ε => ω.w (spH (step3 s) (fun x i => U (x, i)) (y, ε) j)]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := steps3 j
  have a1 : step3 s (pl1 j) (y, fun _ => false) = (y, c1 (pl1 j)) := st0 s _ _ _ _ rfl b1
  have a2 : step3 s (pl2 j) (y, fun _ => false) = (y, c1 (pl2 j)) := st0 s _ _ _ _ rfl b2
  have a3 : step3 s (pl1 j) (y, c1 (pl1 j)) = (s (pl1 j) y, fun _ => false) := st1 s _ _ _ _ b3.1 b3.2
  have a4 : step3 s (pl2 j) (y, c1 (pl1 j)) = (y, c2 j) := st0 s _ _ _ _ b4.1 b4.2
  have a5 : step3 s (pl1 j) (y, c1 (pl2 j)) = (y, c2 j) := st0 s _ _ _ _ b5.1 b5.2
  have a6 : step3 s (pl2 j) (y, c1 (pl2 j)) = (s (pl2 j) y, fun _ => false) := st1 s _ _ _ _ b6.1 b6.2
  have a7 : step3 s (pl1 j) (y, c2 j) = (s (pl1 j) y, c1 (pl2 j)) := st1 s _ _ _ _ b7.1 b7.2
  have a8 : step3 s (pl2 j) (y, c2 j) = (s (pl2 j) y, c1 (pl1 j)) := st1 s _ _ _ _ b8.1 b8.2
  simp only [spH, a1, a2, a3, a4, a5, a6, a7, a8]
  rfl

/-- The links inside the faces of the coarse slice. -/
def inS (k : (Y × Fin 3) × Fin 4) : Dbl3 Y × Fin 3 := ((k.1.1, (in4 k.1.2 k.2).1), (in4 k.1.2 k.2).2)

theorem inS_inj : Function.Injective (inS (Y := Y)) := by
  rintro ⟨⟨y, p⟩, j⟩ ⟨⟨y', p'⟩, j'⟩ h
  simp only [inS, Prod.mk.injEq] at h
  have h2 : in4 p j = in4 p' j' := Prod.ext h.1.2 h.2
  have h3 := @in4_inj (p, j) (p', j') h2
  simp only [Prod.mk.injEq] at h3
  rw [h.1.1, h3.1, h3.2]

theorem flat {X : Type} [Fintype X] (F : (X → Fin 3 → SUN 2) → ℝ) :
    ∫ U, F U ∂sliceM X = ∫ U, F (fun x i => U (x, i)) ∂hM (X × Fin 3) :=
  ((measurePreserving_curry (ι := X) (κ := Fin 3) (sunHaar 2)).integral_comp' (f := MeasurableEquiv.curry X (Fin 3) (SUN 2)) F).symm

/-- The joined links have product Haar measure. -/
theorem integral_join3 {G : (Y → Fin 3 → SUN 2) → ℝ} (hG : Continuous G) : ∫ U, G (join3 U) ∂sliceM (Dbl3 Y) = ∫ V, G V ∂sliceM Y := by
  rw [flat, flat]
  have hι : Function.Injective fun l : Y × Fin 3 => (((l.1, fun _ => false), l.2) : Dbl3 Y × Fin 3) := by
    rintro ⟨y, μ⟩ ⟨y', μ'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1.1, h.2]
  have hc : Continuous fun U : Dbl3 Y × Fin 3 → SUN 2 => G (join3 fun x i => U (x, i)) := hG.comp (by unfold join3; fun_prop)
  have hG' : Continuous fun V : Y × Fin 3 → SUN 2 => G fun y i => V (y, i) := hG.comp (by fun_prop)
  rw [integral_ovr hι hc]
  have h1 : ∀ U : Dbl3 Y × Fin 3 → SUN 2,
      ∫ c, G (join3 fun x i => ovr (fun l : Y × Fin 3 => (((l.1, fun _ => false), l.2) : Dbl3 Y × Fin 3)) U c (x, i)) ∂hM (Y × Fin 3) =
      ∫ V, G (fun y i => V (y, i)) ∂hM (Y × Fin 3) := fun U => by
    have e : ∀ c : Y × Fin 3 → SUN 2,
        (join3 fun x i => ovr (fun l : Y × Fin 3 => (((l.1, fun _ => false), l.2) : Dbl3 Y × Fin 3)) U c (x, i)) =
        fun y i => (fun l : Y × Fin 3 => c l * U ((l.1, c1 l.2), l.2)) (y, i) := fun c => by
      funext y i
      have h1 : ovr (fun l : Y × Fin 3 => (((l.1, fun _ => false), l.2) : Dbl3 Y × Fin 3)) U c ((y, fun _ => false), i) = c (y, i) :=
        ovr_in hι U c (y, i)
      show ovr _ U c ((y, fun _ => false), i) * ovr _ U c ((y, c1 i), i) = c (y, i) * U ((y, c1 i), i)
      rw [h1, ovr_out U c]
      intro k h
      simp only [Prod.mk.injEq] at h
      have := congrFun h.1.2 i
      simp [c1] at this
    simp only [e]
    have m : MeasurePreserving (fun c : Y × Fin 3 → SUN 2 => fun l : Y × Fin 3 => c l * U ((l.1, c1 l.2), l.2)) (hM (Y × Fin 3))
        (hM (Y × Fin 3)) :=
      measurePreserving_pi (fun _ => sunHaar 2) (fun _ => sunHaar 2) (f := fun (l : Y × Fin 3) (c : SUN 2) => c * U ((l.1, c1 l.2), l.2))
        fun l => measurePreserving_mul_right (sunHaar 2) _
    have h2 := integral_map (μ := hM (Y × Fin 3)) m.measurable.aemeasurable hG'.aestronglyMeasurable
    rw [m.map_eq] at h2
    exact h2.symm
  simp only [h1, integral_const, probReal_univ, one_smul]

/-- **The spatial plaquettes of the moved slice, the links inside the faces integrated out**, are those of the coarse slice with the weight
`mkStep ω`. -/
theorem integral_spaceE (ω : PlaqWeight 2) {G : (Y → Fin 3 → SUN 2) → ℝ} (hG : Continuous G) :
    ∫ U, G (join3 U) * spaceE ω (step3 s) (fun x => θc x.2) U ∂sliceM (Dbl3 Y) =
      ∫ V, G V * spaceE (mkStep ω) s (fun _ _ => 1) V ∂sliceM Y := by
  have cj : Continuous (join3 (Y := Y)) := by unfold join3; fun_prop
  have c0 : Continuous fun U : Dbl3 Y × Fin 3 → SUN 2 =>
      G (join3 fun x i => U (x, i)) * spaceE ω (step3 s) (fun x => θc x.2) fun x i => U (x, i) :=
    (hG.comp (cj.comp (by fun_prop))).mul ((continuous_spaceE ω _ _).comp (by fun_prop))
  have hG2 : Continuous fun V => G V * spaceE (mkStep ω) s (fun _ _ => 1) V := hG.mul (continuous_spaceE (mkStep ω) s _)
  rw [flat, integral_ovr inS_inj c0, ← integral_join3 hG2, flat]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only []
  have o0 : ∀ (c : (Y × Fin 3) × Fin 4 → SUN 2) (y : Y) (i : Fin 3),
      ovr inS U c ((y, fun _ => false), i) = U ((y, fun _ => false), i) := fun c y i =>
    ovr_out U c fun k h => in4_ne_zero k.1.2 k.2 i (Prod.ext (congrArg (fun l => l.1.2) h) (congrArg (fun l => l.2) h))
  have o1 : ∀ (c : (Y × Fin 3) × Fin 4 → SUN 2) (y : Y) (i : Fin 3), ovr inS U c ((y, c1 i), i) = U ((y, c1 i), i) := fun c y i =>
    ovr_out U c fun k h => in4_ne_one k.1.2 k.2 i (Prod.ext (congrArg (fun l => l.1.2) h) (congrArg (fun l => l.2) h))
  have ej : ∀ c, (join3 fun x i => ovr inS U c (x, i)) = join3 fun x i => U (x, i) := fun c => by
    funext y i; simp only [join3, o0, o1]
  have e1 : ∀ c : (Y × Fin 3) × Fin 4 → SUN 2, spaceE ω (step3 s) (fun x => θc x.2) (fun x i => ovr inS U c (x, i)) =
      ∏ q : Y × Fin 3, quad (powW ω) (U ((q.1, fun _ => false), pl1 q.2)) (U ((q.1, c1 (pl1 q.2)), pl1 q.2))
        (U ((s (pl1 q.2) q.1, fun _ => false), pl2 q.2)) (U ((s (pl1 q.2) q.1, c1 (pl2 q.2)), pl2 q.2))
        (U ((s (pl2 q.2) q.1, fun _ => false), pl1 q.2)) (U ((s (pl2 q.2) q.1, c1 (pl1 q.2)), pl1 q.2))
        (U ((q.1, fun _ => false), pl2 q.2)) (U ((q.1, c1 (pl2 q.2)), pl2 q.2)) (fun k => c (q, k)) := fun c => by
    unfold spaceE
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    refine (quad3 s ω (ovr inS U c) y j).trans ?_
    have o2 : ∀ k, ovr inS U c ((y, (in4 j k).1), (in4 j k).2) = c ((y, j), k) := fun k => ovr_in inS_inj U c ((y, j), k)
    simp only [o0, o1, o2]
  simp only [ej, e1]
  rw [integral_const_mul]
  congr 1
  have m := measurePreserving_curry (ι := Y × Fin 3) (κ := Fin 4) (sunHaar 2)
  refine Eq.trans (m.integral_comp' (f := MeasurableEquiv.curry (Y × Fin 3) (Fin 4) (SUN 2))
    (fun c : Y × Fin 3 → Fin 4 → SUN 2 => ∏ q : Y × Fin 3,
      quad (powW ω) (U ((q.1, fun _ => false), pl1 q.2)) (U ((q.1, c1 (pl1 q.2)), pl1 q.2))
        (U ((s (pl1 q.2) q.1, fun _ => false), pl2 q.2)) (U ((s (pl1 q.2) q.1, c1 (pl2 q.2)), pl2 q.2))
        (U ((s (pl2 q.2) q.1, fun _ => false), pl1 q.2)) (U ((s (pl2 q.2) q.1, c1 (pl1 q.2)), pl1 q.2))
        (U ((q.1, fun _ => false), pl2 q.2)) (U ((q.1, c1 (pl2 q.2)), pl2 q.2)) (c q))) ?_
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (q : Y × Fin 3) (c : Fin 4 → SUN 2) =>
      quad (powW ω) (U ((q.1, fun _ => false), pl1 q.2)) (U ((q.1, c1 (pl1 q.2)), pl1 q.2))
        (U ((s (pl1 q.2) q.1, fun _ => false), pl2 q.2)) (U ((s (pl1 q.2) q.1, c1 (pl2 q.2)), pl2 q.2))
        (U ((s (pl2 q.2) q.1, fun _ => false), pl1 q.2)) (U ((s (pl2 q.2) q.1, c1 (pl1 q.2)), pl1 q.2))
        (U ((q.1, fun _ => false), pl2 q.2)) (U ((q.1, c1 (pl2 q.2)), pl2 q.2)) c)]
  unfold spaceE
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun j _ => ?_
  rw [face_integral, pow_one]
  rfl

/-- **The time plaquettes of one step of the moved slice** are those of the coarse slice with the weight `ω⁴ * ω⁴`. -/
theorem linkE_dbl (ω : PlaqWeight 2) (U V : Dbl3 Y → Fin 3 → SUN 2) :
    linkE ω (step3 s) (fun x => τc x.2) U V = linkE (convW (powW ω)) s (fun _ _ => 1) (join3 U) (join3 V) := by
  -- the time links in the middle of the coarse links
  have hι : Function.Injective fun l : Y × Fin 3 => ((l.1, c1 l.2) : Dbl3 Y) := by
    rintro ⟨y, i⟩ ⟨y', i'⟩ h
    simp only [Prod.mk.injEq] at h
    have := congrFun h.2 i
    simp [c1] at this
    rw [h.1, this]
  have hι0 : Function.Injective fun y : Y => ((y, fun _ => false) : Dbl3 Y) := fun y y' h => congrArg Prod.fst h
  have hc : Continuous fun W : Dbl3 Y → SUN 2 => timeE ω (step3 s) (fun x => τc x.2) U W V := by
    unfold timeE
    refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ => (ω.cont.comp ?_).pow _
    fun_prop
  have o : ∀ (W : Dbl3 Y → SUN 2) (c : Y × Fin 3 → SUN 2) (y : Y),
      ovr (fun l : Y × Fin 3 => ((l.1, c1 l.2) : Dbl3 Y)) W c (y, fun _ => false) = W (y, fun _ => false) := fun W c y =>
    ovr_out W c fun k h => by
      have := congrFun (congrArg Prod.snd h) k.2
      simp [c1] at this
  have e1 : ∀ W c, timeE ω (step3 s) (fun x => τc x.2) U (ovr (fun l : Y × Fin 3 => ((l.1, c1 l.2) : Dbl3 Y)) W c) V =
      ∏ l : Y × Fin 3, (powW ω).w ((U (l.1, fun _ => false) l.2)⁻¹ * W (l.1, fun _ => false) * V (l.1, fun _ => false) l.2 * (c l)⁻¹) *
        (powW ω).w (c l * (V (l.1, c1 l.2) l.2 * (W (s l.2 l.1, fun _ => false))⁻¹ * (U (l.1, c1 l.2) l.2)⁻¹)) := fun W c => by
    unfold timeE
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine (prod_ends i fun ε => ω.w (ovr (fun l : Y × Fin 3 => ((l.1, c1 l.2) : Dbl3 Y)) W c (y, ε) * V (y, ε) i *
      (ovr (fun l : Y × Fin 3 => ((l.1, c1 l.2) : Dbl3 Y)) W c (step3 s i (y, ε)))⁻¹ * (U (y, ε) i)⁻¹)).trans ?_
    obtain ⟨b1, b2, b3⟩ := steps1 i
    have a1 : step3 s i (y, fun _ => false) = (y, c1 i) := st0 s _ _ _ _ rfl b1
    have a2 : step3 s i (y, c1 i) = (s i y, fun _ => false) := st1 s _ _ _ _ b2 b3
    have a3 : ovr (fun l : Y × Fin 3 => ((l.1, c1 l.2) : Dbl3 Y)) W c (y, c1 i) = c (y, i) := ovr_in hι W c (y, i)
    simp only [a1, a2, a3, o]
    show ω.w _ ^ 4 * ω.w _ ^ 4 = ω.w _ ^ 4 * ω.w _ ^ 4
    congr 2
    · rw [w_comm ω (W (y, fun _ => false) * V (y, fun _ => false) i * (c (y, i))⁻¹)]
      simp only [mul_assoc]
    · simp only [mul_assoc]
  unfold linkE
  rw [integral_ovr hι hc]
  simp only [e1]
  have e2 : ∀ W : Dbl3 Y → SUN 2, ∫ c, ∏ l : Y × Fin 3,
        (powW ω).w ((U (l.1, fun _ => false) l.2)⁻¹ * W (l.1, fun _ => false) * V (l.1, fun _ => false) l.2 * (c l)⁻¹) *
        (powW ω).w (c l * (V (l.1, c1 l.2) l.2 * (W (s l.2 l.1, fun _ => false))⁻¹ * (U (l.1, c1 l.2) l.2)⁻¹)) ∂hM (Y × Fin 3) =
      timeE (convW (powW ω)) s (fun _ _ => 1) (join3 U) (fun y => W (y, fun _ => false)) (join3 V) := fun W => by
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (l : Y × Fin 3) (c : SUN 2) =>
      (powW ω).w ((U (l.1, fun _ => false) l.2)⁻¹ * W (l.1, fun _ => false) * V (l.1, fun _ => false) l.2 * c⁻¹) *
        (powW ω).w (c * (V (l.1, c1 l.2) l.2 * (W (s l.2 l.1, fun _ => false))⁻¹ * (U (l.1, c1 l.2) l.2)⁻¹)))]
    unfold timeE
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun i _ => ?_
    rw [conv_glue, pow_one, ← (convW (powW ω)).conj (U (y, fun _ => false) i)]
    congr 1
    unfold join3
    group
  simp only [e2]
  -- the time links at the sites of the coarse slice
  have cT : Continuous fun W : Y → SUN 2 => timeE (convW (powW ω)) s (fun _ _ => 1) (join3 U) W (join3 V) := by
    unfold timeE
    refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ => ((convW (powW ω)).cont.comp ?_).pow _
    fun_prop
  have cT' : Continuous fun W : Dbl3 Y → SUN 2 =>
      timeE (convW (powW ω)) s (fun _ _ => 1) (join3 U) (fun y => W (y, fun _ => false)) (join3 V) :=
    cT.comp (f := fun (W : Dbl3 Y → SUN 2) (y : Y) => W (y, fun _ => false)) (by fun_prop)
  refine (integral_ovr hι0 cT').trans ?_
  have e3 : ∀ (W : Dbl3 Y → SUN 2) (c : Y → SUN 2), (fun y => ovr (fun y : Y => ((y, fun _ => false) : Dbl3 Y)) W c (y, fun _ => false)) = c :=
    fun W c => funext fun y => ovr_in hι0 W c y
  simp only [e3, integral_const, probReal_univ, one_smul]

theorem continuous_linkE {X : Type} [Fintype X] (ω : PlaqWeight 2) (sh : Fin 3 → X → X) (τ : X → Fin 3 → ℕ) :
    Continuous fun p : (X → Fin 3 → SUN 2) × (X → Fin 3 → SUN 2) => linkE ω sh τ p.1 p.2 := by
  unfold linkE
  have h := continuous_parametric_integral_of_continuous (μ := siteM X) (s := Set.univ)
    (f := fun (p : (X → Fin 3 → SUN 2) × (X → Fin 3 → SUN 2)) (W : X → SUN 2) => timeE ω sh τ p.1 W p.2) (by
      unfold timeE
      refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ => (ω.cont.comp ?_).pow _
      fun_prop) isCompact_univ
  simpa using h

/-- **Two time steps of the moved slice.** -/
theorem twoE_dbl (ω : PlaqWeight 2) (U V : Dbl3 Y → Fin 3 → SUN 2) :
    twoE ω (step3 s) (fun x => τc x.2) U V = twoE (convW (powW ω)) s (fun _ _ => 1) (join3 U) (join3 V) := by
  unfold twoE
  simp only [linkE_dbl]
  have hc := continuous_linkE (convW (powW ω)) s (fun _ _ => 1)
  exact integral_join3 (G := fun Z => linkE (convW (powW ω)) s (fun _ _ => 1) (join3 U) Z * linkE (convW (powW ω)) s (fun _ _ => 1) Z (join3 V))
    ((hc.comp (f := fun Z => (join3 U, Z)) (by fun_prop)).mul (hc.comp (f := fun Z => (Z, join3 V)) (by fun_prop)))

end doubled

/-! ## The slices of `(ℤ/2m)⁴` -/

section torus

variable (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 * m)]

/-- The coordinate `ρ` of the site is odd. -/
def oddC (x : SliceSite (2 * m)) : Fin 3 → Bool := fun ρ => decide ((x ρ).val % 2 = 1)

/-- The kernel of two time steps of the bond-moved theory on the slices of side `2m`. -/
def movedF (p : SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)) : ℝ :=
  Real.sqrt (spaceE ω (fun i x => sliceShift x i) (fun x => θc (oddC m x)) p.1) *
    twoE ω (fun i x => sliceShift x i) (fun x => τc (oddC m x)) p.1 p.2 *
      Real.sqrt (spaceE ω (fun i x => sliceShift x i) (fun x => θc (oddC m x)) p.2)

/-- A site of the coarse slice and a corner as a site of the fine slice. -/
def fine3 (x : Dbl3 (SliceSite m)) : SliceSite (2 * m) := fun ρ => ((2 * (x.1 ρ).val + (x.2 ρ).toNat : ℕ) : ZMod (2 * m))

theorem fine3_val (x : Dbl3 (SliceSite m)) (ρ : Fin 3) : (fine3 m x ρ).val = 2 * (x.1 ρ).val + (x.2 ρ).toNat := by
  have b1 := ZMod.val_lt (x.1 ρ)
  have c1 := Bool.toNat_le (x.2 ρ)
  unfold fine3
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem oddC_fine3 (x : Dbl3 (SliceSite m)) : oddC m (fine3 m x) = x.2 := by
  funext ρ
  unfold oddC
  rw [fine3_val]
  cases h : x.2 ρ <;> simp [Nat.add_mod]

theorem fine3_bij : Function.Bijective (fine3 m) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x x' h => ?_, ?_⟩
  · have h2 : x.2 = x'.2 := by rw [← oddC_fine3 m x, h, oddC_fine3]
    refine Prod.ext (funext fun ρ => ZMod.val_injective m ?_) h2
    have h1 := congrArg ZMod.val (congrFun h ρ)
    rw [fine3_val, fine3_val, h2] at h1
    omega
  · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring

theorem fine3_step (i : Fin 3) (x : Dbl3 (SliceSite m)) :
    fine3 m (step3 (fun i (y : SliceSite m) => sliceShift y i) i x) = sliceShift (fine3 m x) i := by
  obtain ⟨y, ε⟩ := x
  funext ρ
  by_cases hρ : ρ = i
  · subst hρ
    cases h : ε ρ
    · simp [fine3, step3, h, sliceShift]
    · have e : ((2 * (y ρ + 1).val : ℕ) : ZMod (2 * m)) = ((2 * (y ρ).val + 2 : ℕ) : ZMod (2 * m)) := by
        rw [ZMod.natCast_eq_natCast_iff]
        have h1 : (y ρ + 1).val ≡ (y ρ).val + 1 [MOD m] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simp
        have h2 := Nat.ModEq.mul_left' 2 h1
        rwa [Nat.mul_add] at h2
      have e2 : fine3 m (step3 (fun i (y : SliceSite m) => sliceShift y i) ρ (y, ε)) ρ = ((2 * (y ρ + 1).val : ℕ) : ZMod (2 * m)) := by
        simp [fine3, step3, h, sliceShift]
      have e3 : sliceShift (fine3 m (y, ε)) ρ ρ = ((2 * (y ρ).val + 2 : ℕ) : ZMod (2 * m)) := by
        simp [fine3, h, sliceShift]
        ring
      rw [e2, e3, e]
  · cases h : ε i <;> simp [fine3, step3, h, sliceShift, hρ]

/-- The sites of the fine slice as sites of the coarse one with a corner. -/
def fineE : Dbl3 (SliceSite m) ≃ SliceSite (2 * m) := Equiv.ofBijective _ (fine3_bij m)

/-- The coarse configuration of a fine one. -/
def joinS (U : SliceConfig 2 (2 * m)) : SliceConfig 2 m := join3 fun x => U (fineE m x)

theorem continuous_joinS : Continuous (joinS m) := by unfold joinS join3; fun_prop

theorem spaceE_one (ω : PlaqWeight 2) (V : SliceConfig 2 m) :
    spaceE ω (fun i x => sliceShift x i) (fun _ _ => 1) V = sliceW ω V ^ 2 := by
  unfold spaceE sliceW
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_one]
  exact (Real.sq_sqrt (ω.w_pos _).le).symm

theorem linkE_one (ω : PlaqWeight 2) (U V : SliceConfig 2 m) :
    linkE ω (fun i x => sliceShift x i) (fun _ _ => 1) U V = linkW ω U V := by
  unfold linkE linkW timeE timeW
  simp only [pow_one]
  rfl

theorem twoE_fine (U V : SliceConfig 2 (2 * m)) :
    twoE ω (fun i x => sliceShift x i) (fun x => τc (oddC m x)) U V = linkW (mkStep ω) (joinS m U) (joinS m V) := by
  rw [twoE_relabel ω (fun i (x : SliceSite (2 * m)) => sliceShift x i) (step3 fun i (y : SliceSite m) => sliceShift y i) (fineE m) (fun i x => fine3_step m i x)]
  have e : (fun y => τc (oddC m (fineE m y))) = fun x : Dbl3 (SliceSite m) => τc x.2 := funext fun x => by
    rw [show oddC m (fineE m x) = x.2 from oddC_fine3 m x]
  rw [e, twoE_dbl]
  unfold twoE
  simp only [linkE_one]
  unfold mkStep
  rw [linkW_conv]
  rfl

/-- The factor between the fine slice and the coarse one. -/
def facS (U : SliceConfig 2 (2 * m)) : ℝ :=
  Real.sqrt (spaceE ω (fun i x => sliceShift x i) (fun x => θc (oddC m x)) U) / sliceW (mkStep ω) (joinS m U)

theorem facS_pos (U : SliceConfig 2 (2 * m)) : 0 < facS ω m U :=
  div_pos (Real.sqrt_pos.2 (spaceE_pos ω _ _ U)) (sliceW_pos _ _)

theorem continuous_facS : Continuous (facS ω m) :=
  (Real.continuous_sqrt.comp (continuous_spaceE ω _ _)).div ((continuous_sliceW _).comp (continuous_joinS m)) fun _ => (sliceW_pos _ _).ne'

theorem movedF_eq (p : SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m)) :
    movedF ω m p = facS ω m p.1 * kernelW (mkStep ω) m (joinS m p.1, joinS m p.2) * facS ω m p.2 := by
  unfold movedF
  rw [twoE_fine, kernelW_apply]
  unfold facS
  have h1 := (sliceW_pos (mkStep ω) (joinS m p.1)).ne'
  have h2 := (sliceW_pos (mkStep ω) (joinS m p.2)).ne'
  field_simp

/-- **The kernel of two time steps of the bond-moved theory**, as a continuous function. -/
def movedK : C(SliceConfig 2 (2 * m) × SliceConfig 2 (2 * m), ℝ) :=
  ⟨movedF ω m, by
    rw [show movedF ω m = _ from funext (movedF_eq ω m)]
    exact (((continuous_facS ω m).comp continuous_fst).mul ((kernelW (mkStep ω) m).continuous.comp
      (((continuous_joinS m).comp continuous_fst).prodMk ((continuous_joinS m).comp continuous_snd)))).mul
        ((continuous_facS ω m).comp continuous_snd)⟩

theorem movedK_eq (U V : SliceConfig 2 (2 * m)) :
    movedK ω m (U, V) = facS ω m U * kernelW (mkStep ω) m (joinS m U, joinS m V) * facS ω m V := movedF_eq ω m (U, V)

/-- **Two time steps of the bond-moved theory on the slices of side `2m`.** -/
def movedT : L2 (sliceHaar 2 (2 * m)) →L[ℝ] L2 (sliceHaar 2 (2 * m)) := kerOp (sliceHaar 2 (2 * m)) (movedK ω m)

theorem integral_facS (F : C(SliceConfig 2 m, ℝ)) :
    ∫ U, F (joinS m U) * facS ω m U ^ 2 ∂sliceHaar 2 (2 * m) = ∫ V, F V ∂sliceHaar 2 m := by
  have e : ∀ U : SliceConfig 2 (2 * m), F (joinS m U) * facS ω m U ^ 2 =
      (fun Z : Dbl3 (SliceSite m) → Fin 3 → SUN 2 => F (join3 Z) / sliceW (mkStep ω) (join3 Z) ^ 2 *
        spaceE ω (step3 fun i (y : SliceSite m) => sliceShift y i) (fun x => θc x.2) Z) fun x => U (fineE m x) := fun U => by
    have h1 : spaceE ω (fun i x => sliceShift x i) (fun x => θc (oddC m x)) U =
        spaceE ω (step3 fun i (y : SliceSite m) => sliceShift y i) (fun x => θc x.2) fun x => U (fineE m x) := by
      rw [spaceE_relabel ω (fun i (x : SliceSite (2 * m)) => sliceShift x i) (step3 fun i (y : SliceSite m) => sliceShift y i) (fineE m) (fun i x => fine3_step m i x)]
      congr 1
      funext x
      rw [show oddC m (fineE m x) = x.2 from oddC_fine3 m x]
    unfold facS
    rw [div_pow, Real.sq_sqrt (spaceE_pos ω _ _ U).le, h1]
    show F (joinS m U) * (_ / sliceW (mkStep ω) (joinS m U) ^ 2) = F (joinS m U) / sliceW (mkStep ω) (joinS m U) ^ 2 * _
    ring
  simp only [e]
  refine (slice_relabel (fineE m) (fun Z : Dbl3 (SliceSite m) → Fin 3 → SUN 2 => F (join3 Z) / sliceW (mkStep ω) (join3 Z) ^ 2 *
    spaceE ω (step3 fun i (y : SliceSite m) => sliceShift y i) (fun x => θc x.2) Z)).trans ?_
  have hG : Continuous fun V : SliceConfig 2 m => F V / sliceW (mkStep ω) V ^ 2 :=
    F.continuous.div ((continuous_sliceW _).pow 2) fun V => (pow_pos (sliceW_pos _ V) 2).ne'
  refine (integral_spaceE (fun i (y : SliceSite m) => sliceShift y i) ω hG).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show F V / sliceW (mkStep ω) V ^ 2 * spaceE (mkStep ω) _ _ V = F V
  rw [spaceE_one]
  exact div_mul_cancel₀ _ (pow_pos (sliceW_pos (mkStep ω) V) 2).ne'

/-- **The operator form of the decimation**: two time steps of the bond-moved theory on the slices of side `2m` have the ratio of one step of
the blocked theory on the slices of side `m`, exactly. -/
theorem moved_hasRatio_iff {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    HasRatio (movedT ω m) r ↔ HasRatio (transferW (mkStep ω) m) r := by
  refine hasRatio_pull (sliceHaar 2 (2 * m)) (sliceHaar 2 m) ⟨joinS m, continuous_joinS m⟩ ⟨facS ω m, continuous_facS ω m⟩
    (integral_facS ω m) (movedK_eq ω m) (fun U V => ?_) (kernelW_symm _) (fun p => ?_) (kernelW_pos _) hr0 hr
  · rw [movedK_eq, movedK_eq, kernelW_symm]; ring
  · obtain ⟨U, V⟩ := p
    rw [movedK_eq]
    exact mul_pos (mul_pos (facS_pos ω m U) (kernelW_pos _ _)) (facS_pos ω m V)

end torus

end RH.WeakCoupling

#print axioms RH.WeakCoupling.integral_spaceE
#print axioms RH.WeakCoupling.linkE_dbl
#print axioms RH.WeakCoupling.twoE_dbl
#print axioms RH.WeakCoupling.movedK_eq
#print axioms RH.WeakCoupling.moved_hasRatio_iff
