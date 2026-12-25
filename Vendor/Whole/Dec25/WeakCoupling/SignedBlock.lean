import Vendor.Whole.Dec25.WeakCoupling.SpaceDecimation
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.SignFlip

/-!
# Signs of the centre pass through the block step

`partS ω sh θ σ` is the partition function with the weight `ω(±U)^θ` on every plaquette, the sign `σ x p ∈ ℤ/2` of the centre of `SU(2)`
given plaquette by plaquette. With `σ = 0` it is `partW`.

* `partS_cob`: signs that come from the links (`cob`) do not change it.
* **`bondMove_sign_avg`**: moving the bonds, for every pattern of signs: the partition function with the signs `σ` is at most the mean, over
  the sixteen corners, of the bond-moved ones with `σ` translated. No hypothesis on `σ`. `bondMove_sign`: when the sixteen agree, one of them.
* **`decimation_sign`**: the blocking, **exactly and for every pattern of signs**: the bond-moved doubled lattice with the signs `σ` is the lattice
  `Y` with the weight `mkStep ω` and the signs `coarse σ`, the sum of `σ` over the four small faces of a face.

On the torus, with the wrapped planes and Wilson's weight: `SignedTorus.lean`.

Why it works: a sign is central, so it moves through a convolution and the four signs of a face multiply (`face_integral_sign`).

Used by name: `partW`, `dstep`, `corner`, `move`, `sum_move` (`BondMove.lean`); `face_integral`, `integral_ovr`, `integral_joinL`
(`SpaceDecimation.lean`); `cs` and its laws (`YMCentre/Twist/SignFlip.lean`).

**What this does not give.** The bound on the fine lattice is from above, with the signs and without them (`partW_le_mkStep`). The weight of the flux is read
from the ratio of the two, and two upper bounds do not bound a ratio. Nothing here is an area law, for the blocked weight or for Wilson's.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.OneBox
open YMCentre.Twist.ElectricRP (cs cs_zero cs_add cs_comm cs_inv cs_mul_inv cs_mul_cs_mul)

/-! ## The partition function with signs -/

section general

variable {X : Type} [Fintype X] (ω : PlaqWeight 2) (sh : Fin 4 → X → X)

/-- The product of the weights `w(± U)^θ` over the plaquettes. -/
def prodS (θ : X → Plane → ℕ) (σ : X → Plane → ZMod 2) (U : X → Fin 4 → SUN 2) : ℝ :=
  ∏ x : X, ∏ p : Plane, ω.w (cs (σ x p) * plaq4 sh U x p.1.1 p.1.2) ^ θ x p

/-- **The partition function with the weight `w(± U)^θ` on every plaquette.** -/
def partS (θ : X → Plane → ℕ) (σ : X → Plane → ZMod 2) : ℝ := ∫ U, prodS ω sh θ σ U ∂linkM X

theorem prodS_zero (θ : X → Plane → ℕ) : prodS ω sh θ (fun _ _ => 0) = prodW ω sh θ := by
  funext U; simp only [prodS, prodW, cs_zero, one_mul]

/-- Without signs it is `partW`. -/
theorem partS_zero (θ : X → Plane → ℕ) : partS ω sh θ (fun _ _ => 0) = partW ω sh θ := by
  unfold partS partW; rw [prodS_zero]

theorem continuous_prodS (θ : X → Plane → ℕ) (σ : X → Plane → ZMod 2) : Continuous (prodS ω sh θ σ) := by
  unfold prodS plaq4
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun p _ => (ω.cont.comp ?_).pow _
  fun_prop

theorem prodS_pos (θ : X → Plane → ℕ) (σ : X → Plane → ZMod 2) (U : X → Fin 4 → SUN 2) : 0 < prodS ω sh θ σ U :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => pow_pos (ω.w_pos _) _

theorem integrable_prodS (θ : X → Plane → ℕ) (σ : X → Plane → ZMod 2) : Integrable (prodS ω sh θ σ) (linkM X) :=
  (continuous_prodS ω sh θ σ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A relabelling of the sites that respects the shifts does not change the partition function. -/
theorem partS_equiv {Y : Type} [Fintype Y] (shY : Fin 4 → Y → Y) (e : X ≃ Y) (h : ∀ μ x, e (sh μ x) = shY μ (e x))
    (θ : Y → Plane → ℕ) (σ : Y → Plane → ZMod 2) :
    partS ω sh (fun x p => θ (e x) p) (fun x p => σ (e x) p) = partS ω shY θ σ := by
  have m : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN 2) e).symm (linkM Y) (linkM X) :=
    (measurePreserving_piCongrLeft (fun _ : Y => Measure.pi fun _ : Fin 4 => sunHaar 2) e).symm _
  unfold partS
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN 2) e).symm)]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show prodS ω sh _ _ (fun x μ => V (e x) μ) = prodS ω shY θ σ V
  refine Eq.trans (Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun p _ => ?_)
    (Equiv.prod_comp e fun y => ∏ p : Plane, ω.w (cs (σ y p) * plaq4 shY V y p.1.1 p.1.2) ^ θ y p)
  simp only [plaq4, h]

/-- The signs on the plaquettes that come from signs on the links. -/
def cob (z : X → Fin 4 → ZMod 2) (x : X) (p : Plane) : ZMod 2 :=
  z x p.1.1 + z (sh p.1.1 x) p.1.2 + z (sh p.1.2 x) p.1.1 + z x p.1.2

theorem plaq4_flip (z : X → Fin 4 → ZMod 2) (U : X → Fin 4 → SUN 2) (x : X) (p : Plane) :
    plaq4 sh (fun x μ => cs (z x μ) * U x μ) x p.1.1 p.1.2 = cs (cob sh z x p) * plaq4 sh U x p.1.1 p.1.2 := by
  simp only [plaq4, cob]
  rw [cs_mul_inv, cs_mul_inv, cs_mul_cs_mul, cs_mul_cs_mul, cs_mul_cs_mul]

/-- **Signs that come from the links do not change the partition function.** -/
theorem partS_cob (θ : X → Plane → ℕ) (σ : X → Plane → ZMod 2) (z : X → Fin 4 → ZMod 2) :
    partS ω sh θ (fun x p => σ x p + cob sh z x p) = partS ω sh θ σ := by
  have m : MeasurePreserving (fun (U : X → Fin 4 → SUN 2) x μ => cs (z x μ) * U x μ) (linkM X) (linkM X) :=
    measurePreserving_pi (fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar 2) (fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar 2)
      (f := fun x (V : Fin 4 → SUN 2) μ => cs (z x μ) * V μ) fun x =>
        measurePreserving_pi (fun _ : Fin 4 => sunHaar 2) (fun _ : Fin 4 => sunHaar 2) (f := fun μ (g : SUN 2) => cs (z x μ) * g)
          fun μ => measurePreserving_mul_left (sunHaar 2) (cs (z x μ))
  have h := integral_map (μ := linkM X) m.measurable.aemeasurable (continuous_prodS ω sh θ σ).aestronglyMeasurable
  rw [m.map_eq] at h
  unfold partS
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show prodS ω sh θ _ U = prodS ω sh θ σ (fun x μ => cs (z x μ) * U x μ)
  unfold prodS
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun p _ => ?_
  rw [plaq4_flip, ← mul_assoc, ← cs_add]

/-- **Moving weights with average `1`, with signs**: the partition function is at most the mean of the moved ones, each with the signs
translated. -/
theorem partS_le_average {G : Type} [Fintype G] [Nonempty G] (T : G → (X ≃ X)) (hT : ∀ g μ x, T g (sh μ x) = sh μ (T g x))
    (θ : X → Plane → ℕ) (hθ : ∀ x p, ∑ g, θ (T g x) p = Fintype.card G) (σ : X → Plane → ZMod 2) :
    partS ω sh (fun _ _ => 1) σ ≤ ∑ g : G, (Fintype.card G : ℝ)⁻¹ * partS ω sh θ (fun x p => σ ((T g).symm x) p) := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ U, prodS ω sh (fun _ _ => 1) σ U ≤
      ∑ g : G, (Fintype.card G : ℝ)⁻¹ * prodS ω sh (fun x p => θ (T g x) p) σ U := fun U => by
    have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : G => (Fintype.card G : ℝ)⁻¹)
      (fun g => prodS ω sh (fun x p => θ (T g x) p) σ U) (fun _ _ => (inv_pos.2 hn).le)
      (by simp [hn.ne']) (fun g _ => (prodS_pos ω sh _ σ U).le)
    refine le_trans (le_of_eq ?_) h1
    rw [Real.finsetProd_rpow _ _ fun g _ => (prodS_pos ω sh _ σ U).le]
    have h2 : ∏ g : G, prodS ω sh (fun x p => θ (T g x) p) σ U = prodS ω sh (fun _ _ => 1) σ U ^ Fintype.card G := by
      unfold prodS
      rw [Finset.prod_comm, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [Finset.prod_comm, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Finset.prod_pow_eq_pow_sum, hθ, pow_one]
    rw [h2, Real.pow_rpow_inv_natCast (prodS_pos ω sh _ σ U).le Fintype.card_ne_zero]
  have hi : ∀ g : G, Integrable (fun U => (Fintype.card G : ℝ)⁻¹ * prodS ω sh (fun x p => θ (T g x) p) σ U) (linkM X) := fun g =>
    (integrable_prodS ω sh _ σ).const_mul _
  calc partS ω sh (fun _ _ => 1) σ
      ≤ ∫ U, ∑ g : G, (Fintype.card G : ℝ)⁻¹ * prodS ω sh (fun x p => θ (T g x) p) σ U ∂linkM X :=
        integral_mono (integrable_prodS ω sh _ σ) (integrable_finsetSum _ fun g _ => hi g) hpt
    _ = _ := by
        rw [integral_finsetSum _ fun g _ => hi g]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [integral_const_mul, ← partS_equiv ω sh sh (T g) (hT g) θ fun x p => σ ((T g).symm x) p]
        simp only [Equiv.symm_apply_apply]
        rfl

end general

/-! ## Moving the bonds -/

section doubled

variable {Y : Type} [Fintype Y] (s : Fin 4 → Equiv.Perm Y)

/-- **Bond moving with signs, for every pattern**: at most the mean over the sixteen corners. -/
theorem bondMove_sign_avg (ω : PlaqWeight 2) (hs : ∀ μ ν y, s μ (s ν y) = s ν (s μ y)) (σ : Dbl Y → Plane → ZMod 2) :
    partS ω (dstep s) (fun _ _ => 1) σ ≤
      ∑ δ : Fin 4 → Bool, (Fintype.card (Fin 4 → Bool) : ℝ)⁻¹ * partS ω (dstep s) move (fun x p => σ ((corner s δ).symm x) p) :=
  partS_le_average ω (dstep s) (corner s) (fun δ μ x => corner_comm s hs δ μ x) move (fun x p => sum_move s x p) σ

/-- **Bond moving with signs** when the translates of the pattern have one bond-moved partition function. -/
theorem bondMove_sign (ω : PlaqWeight 2) (hs : ∀ μ ν y, s μ (s ν y) = s ν (s μ y)) (σ : Dbl Y → Plane → ZMod 2)
    (hσ : ∀ δ, partS ω (dstep s) move (fun x p => σ ((corner s δ).symm x) p) = partS ω (dstep s) move σ) :
    partS ω (dstep s) (fun _ _ => 1) σ ≤ partS ω (dstep s) move σ := by
  refine (bondMove_sign_avg s ω hs σ).trans (le_of_eq ?_)
  simp only [hσ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-! ## One face -/

theorem cs_left (z : ZMod 2) (A B : SUN 2) : A * (cs z * B) = cs z * (A * B) := by
  rw [← mul_assoc, ← cs_comm, mul_assoc]

/-- Four signs on the small faces are signs on four of the outer links, one for each face. -/
theorem quad_sign (u : PlaqWeight 2) (z₀ z₁ z₂ z₃ : ZMod 2) (A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ : SUN 2) (c : Fin 4 → SUN 2) :
    u.w (cs z₀ * (A₀ * c 0 * (c 1)⁻¹ * D₀⁻¹)) * u.w (cs z₁ * (A₁ * B₀ * (c 2)⁻¹ * (c 0)⁻¹)) *
      (u.w (cs z₂ * (c 1 * c 3 * C₀⁻¹ * D₁⁻¹)) * u.w (cs z₃ * (c 2 * B₁ * C₁⁻¹ * (c 3)⁻¹))) =
    quad u (cs z₀ * A₀) (cs z₁ * A₁) B₀ (cs z₃ * B₁) (cs z₂ * C₀) C₁ D₀ D₁ c := by
  unfold quad
  rw [cs_mul_inv z₂ C₀, cs_left z₂ (c 1 * c 3), cs_left z₃ (c 2)]
  simp only [mul_assoc]

/-- **The four small faces glued, with signs**: the signs multiply. -/
theorem face_integral_sign (u : PlaqWeight 2) (z₀ z₁ z₂ z₃ : ZMod 2) (A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ : SUN 2) :
    ∫ c, quad u (cs z₀ * A₀) (cs z₁ * A₁) B₀ (cs z₃ * B₁) (cs z₂ * C₀) C₁ D₀ D₁ c ∂hM (Fin 4) =
      (convW (convW u)).w (cs (z₀ + z₁ + z₂ + z₃) * (A₀ * A₁ * (B₀ * B₁) * (C₀ * C₁)⁻¹ * (D₀ * D₁)⁻¹)) := by
  rw [face_integral, cs_mul_cs_mul, cs_left z₃ B₀, cs_mul_cs_mul, mul_assoc (cs z₂) C₀ C₁, cs_mul_inv, cs_mul_cs_mul,
    mul_assoc (cs _) _ (D₀ * D₁)⁻¹, add_right_comm]

/-! ## The blocking -/

/-- The sign of a face of `Y`: the sum of the signs of its four small faces. -/
def coarse (σ : Dbl Y → Plane → ZMod 2) (y : Y) (p : Plane) : ZMod 2 :=
  σ (y, fun _ => false) p + σ (y, one1 p.1.1) p + σ (y, one1 p.1.2) p + σ (y, two2 p) p

/-- The four small faces of the face `q`, with their signs, as `quad`. -/
def signQuad (ω : PlaqWeight 2) (σ : Dbl Y → Plane → ZMod 2) (U : Dbl Y × Fin 4 → SUN 2) (q : Y × Plane) (c : Fin 4 → SUN 2) : ℝ :=
  quad (powW ω) (cs (σ (q.1, fun _ => false) q.2) * U ((q.1, fun _ => false), q.2.1.1))
    (cs (σ (q.1, one1 q.2.1.1) q.2) * U ((q.1, one1 q.2.1.1), q.2.1.1))
    (U ((s q.2.1.1 q.1, fun _ => false), q.2.1.2))
    (cs (σ (q.1, two2 q.2) q.2) * U ((s q.2.1.1 q.1, one1 q.2.1.2), q.2.1.2))
    (cs (σ (q.1, one1 q.2.1.2) q.2) * U ((s q.2.1.2 q.1, fun _ => false), q.2.1.1))
    (U ((s q.2.1.2 q.1, one1 q.2.1.1), q.2.1.1))
    (U ((q.1, fun _ => false), q.2.1.2)) (U ((q.1, one1 q.2.1.2), q.2.1.2)) c

theorem quad_eq_sign (ω : PlaqWeight 2) (σ : Dbl Y → Plane → ZMod 2) (U : Dbl Y × Fin 4 → SUN 2) (y : Y) (p : Plane) :
    ∏ ε : Fin 4 → Bool, ω.w (cs (σ (y, ε) p) * plaq4 (dstep s) (fun x μ => U (x, μ)) (y, ε) p.1.1 p.1.2) ^ moveC ε p =
      signQuad s ω σ U (y, p) (fun j => U (inL ((y, p), j))) := by
  rw [prod_corners p fun ε => ω.w (cs (σ (y, ε) p) * plaq4 (dstep s) (fun x μ => U (x, μ)) (y, ε) p.1.1 p.1.2)]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := corner_steps p
  have a1 : dstep s p.1.1 (y, fun _ => false) = (y, one1 p.1.1) := step_corner s _ _ _ _ rfl b1
  have a2 : dstep s p.1.2 (y, fun _ => false) = (y, one1 p.1.2) := step_corner s _ _ _ _ rfl b2
  have a3 : dstep s p.1.1 (y, one1 p.1.1) = (s p.1.1 y, fun _ => false) := step_corner' s _ _ _ _ b3.1 b3.2
  have a4 : dstep s p.1.2 (y, one1 p.1.1) = (y, two2 p) := step_corner s _ _ _ _ b4.1 b4.2
  have a5 : dstep s p.1.1 (y, one1 p.1.2) = (y, two2 p) := step_corner s _ _ _ _ b5.1 b5.2
  have a6 : dstep s p.1.2 (y, one1 p.1.2) = (s p.1.2 y, fun _ => false) := step_corner' s _ _ _ _ b6.1 b6.2
  have a7 : dstep s p.1.1 (y, two2 p) = (s p.1.1 y, one1 p.1.2) := step_corner' s _ _ _ _ b7.1 b7.2
  have a8 : dstep s p.1.2 (y, two2 p) = (s p.1.2 y, one1 p.1.1) := step_corner' s _ _ _ _ b8.1 b8.2
  simp only [plaq4, a1, a2, a3, a4, a5, a6, a7, a8]
  unfold signQuad
  rw [← quad_sign]
  rfl

/-- **The blocking with signs, exactly and for every pattern**: the bond-moved doubled lattice with the signs `σ` is the lattice `Y` with the weight
`mkStep ω` and the signs `coarse σ`. -/
theorem decimation_sign (ω : PlaqWeight 2) (σ : Dbl Y → Plane → ZMod 2) :
    partS ω (dstep s) move σ = partS (mkStep ω) (fun μ => s μ) (fun _ _ => 1) (coarse σ) := by
  have flat : ∀ {X : Type} [Fintype X] (ω : PlaqWeight 2) (sh : Fin 4 → X → X) (θ : X → Plane → ℕ) (σ : X → Plane → ZMod 2),
      partS ω sh θ σ = ∫ U, prodS ω sh θ σ (fun x μ => U (x, μ)) ∂hM (X × Fin 4) := fun {X} _ ω sh θ σ =>
    ((RH.TransferOperator.measurePreserving_curry (ι := X) (κ := Fin 4) (sunHaar 2)).integral_comp'
      (f := MeasurableEquiv.curry X (Fin 4) (SUN 2)) (prodS ω sh θ σ)).symm
  rw [flat, flat]
  have c1 : Continuous fun U : Dbl Y × Fin 4 → SUN 2 => prodS ω (dstep s) move σ fun x μ => U (x, μ) :=
    (continuous_prodS ω _ _ _).comp (by fun_prop)
  have c2 : Continuous fun V : Y × Fin 4 → SUN 2 => prodS (mkStep ω) (fun μ => s μ) (fun _ _ => 1) (coarse σ) fun x μ => V (x, μ) :=
    (continuous_prodS (mkStep ω) _ _ _).comp (by fun_prop)
  rw [integral_ovr inL_inj c1, ← integral_joinL c2]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only []
  have o0 : ∀ (c : (Y × Plane) × Fin 4 → SUN 2) (y : Y) (μ : Fin 4),
      ovr inL U c ((y, fun _ => false), μ) = U ((y, fun _ => false), μ) := fun c y μ =>
    ovr_out U c fun k h => inner4_ne_zero k.1.2 k.2 μ (Prod.ext (congrArg (fun l => l.1.2) h) (congrArg (fun l => l.2) h))
  have o1 : ∀ (c : (Y × Plane) × Fin 4 → SUN 2) (y : Y) (μ : Fin 4),
      ovr inL U c ((y, one1 μ), μ) = U ((y, one1 μ), μ) := fun c y μ =>
    ovr_out U c fun k h => inner4_ne_one k.1.2 k.2 μ (Prod.ext (congrArg (fun l => l.1.2) h) (congrArg (fun l => l.2) h))
  have e1 : ∀ c : (Y × Plane) × Fin 4 → SUN 2, prodS ω (dstep s) move σ (fun x μ => ovr inL U c (x, μ)) =
      ∏ q : Y × Plane, signQuad s ω σ U q (fun j => c (q, j)) := fun c => by
    unfold prodS
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun p _ => ?_
    refine (quad_eq_sign s ω σ (ovr inL U c) y p).trans ?_
    simp only [signQuad, o0, o1, ovr_in inL_inj]
  simp only [e1]
  have m := RH.TransferOperator.measurePreserving_curry (ι := Y × Plane) (κ := Fin 4) (sunHaar 2)
  have e2 := m.integral_comp' (f := MeasurableEquiv.curry (Y × Plane) (Fin 4) (SUN 2))
    (fun c : Y × Plane → Fin 4 → SUN 2 => ∏ q : Y × Plane, signQuad s ω σ U q (c q))
  refine Eq.trans e2 ?_
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (q : Y × Plane) (c : Fin 4 → SUN 2) => signQuad s ω σ U q c)]
  unfold prodS
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun p _ => ?_
  unfold signQuad
  rw [face_integral_sign, pow_one]
  rfl

/-- **The fine lattice with signs against the blocked one**, for a pattern whose translates agree. -/
theorem partS_le_mkStep (ω : PlaqWeight 2) (hs : ∀ μ ν y, s μ (s ν y) = s ν (s μ y)) (σ : Dbl Y → Plane → ZMod 2)
    (hσ : ∀ δ, partS ω (dstep s) move (fun x p => σ ((corner s δ).symm x) p) = partS ω (dstep s) move σ) :
    partS ω (dstep s) (fun _ _ => 1) σ ≤ partS (mkStep ω) (fun μ => s μ) (fun _ _ => 1) (coarse σ) :=
  (bondMove_sign s ω hs σ hσ).trans (decimation_sign s ω σ).le

end doubled

end RH.WeakCoupling

#print axioms RH.WeakCoupling.partS_cob
#print axioms RH.WeakCoupling.bondMove_sign_avg
#print axioms RH.WeakCoupling.face_integral_sign
#print axioms RH.WeakCoupling.decimation_sign
#print axioms RH.WeakCoupling.partS_le_mkStep
