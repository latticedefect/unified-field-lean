import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

variable {ι : Type}

def rotated (U : C(Ω, ι → SUN 2)) (f : C(Ω × (ι → SUN 2), ℝ))
    (r : ι → SUN 2) : C(Ω, ℝ) :=
  ⟨fun u => f (u, r * U u),
    f.continuous.comp (continuous_id.prodMk (continuous_const.mul U.continuous))⟩

variable [Fintype ι]

def rotations (ι : Type) [Fintype ι] : Measure (ι → SUN 2) :=
  Measure.pi fun _ : ι => sunHaar 2

theorem joint_moment (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (U : C(Ω, ι → SUN 2)) (f : C(Ω × (ι → SUN 2), ℝ)) (Y : C(Ω, ℝ))
    (A : C(Ω, ℝ)) (ha : ∀ u, (∫ r, f (u, r) ∂(rotations ι)) = A u) :
    let Z := fun r => total β S x (rotated U f r * Y)
    Integrable Z (rotations ι) ∧ (∫ r, Z r ∂(rotations ι)) = total β S x (A * Y) := by
  classical
  let μ := Measure.pi fun _ : ι => sunHaar 2
  have hav (u : Ω) (a : ι → SUN 2) : (∫ r, f (u, r * a) ∂μ) = A u := by
    have hm : MeasurePreserving (fun r : ι → SUN 2 => r * a) μ μ :=
      measurePreserving_pi (fun _ => sunHaar 2) (fun _ => sunHaar 2)
        (fun i => measurePreserving_mul_right (sunHaar 2) (a i))
    have hf : AEStronglyMeasurable (fun r => f (u, r)) (Measure.map (fun r => r * a) μ) :=
      (f.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    refine (integral_map hm.measurable.aemeasurable hf).symm.trans ?_
    rw [hm.map_eq]
    exact ha u
  let g := fun (r : ι → SUN 2) (u : Ω) =>
    (rotated U f r * Y * mass β : C(Ω, ℝ)) (splice S x u)
  have hs : Continuous (fun u : Ω => splice S x u) :=
    ((exchange_cont S).comp (continuous_const.prodMk continuous_id)).fst
  have hcont : Continuous (Function.uncurry g) :=
    ((f.continuous.comp ((hs.comp continuous_snd).prodMk
      (continuous_fst.mul (U.continuous.comp (hs.comp continuous_snd))))).mul
      (Y.continuous.comp (hs.comp continuous_snd))).mul
        ((mass (L:=L) β).continuous.comp (hs.comp continuous_snd))
  have hi : Integrable (Function.uncurry g) (μ.prod H) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Z := fun r => total β S x (rotated U f r * Y)
  have hZ : Integrable Z μ := hi.integral_prod_left
  have hz : (∫ r, Z r ∂μ) = total β S x (A * Y) := by
    change (∫ r, ∫ u, g r u ∂H ∂μ) = total β S x (A * Y)
    rw [integral_integral_swap (f := g) hi]
    have hg (u : Ω) : (∫ r, g r u ∂μ) =
        (A * Y * mass β : C(Ω, ℝ)) (splice S x u) := by
      change (∫ r, f (splice S x u, r * U (splice S x u)) * Y (splice S x u) * mass β (splice S x u) ∂μ) =
        A (splice S x u) * Y (splice S x u) * mass β (splice S x u)
      rw [integral_mul_const, integral_mul_const, hav]
    simp_rw [hg]
    rfl
  exact ⟨hZ,hz⟩

/-- Tangency at cA-Y preserves the whole square of the projection. -/
theorem joint_square (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (U : C(Ω, ι → SUN 2)) (f : C(Ω × (ι → SUN 2), ℝ)) (Y : C(Ω, ℝ)) (p c : ℝ)
    (hp : 0 ≤ p)
    (A : C(Ω, ℝ)) (ha : ∀ u, (∫ r, f (u, r) ∂(rotations ι)) = A u)
    (ht : ∀ r : ι → SUN 2, p * total β S x ((c • rotated U f r - Y)*(c • rotated U f r - Y)) ≤
      total β S x ((c • rotated U f 1 - Y)*(c • rotated U f 1 - Y))) :
    let X := rotated U f 1
    p * total β S x ((c • A - Y)*(c • A - Y)) ≤ total β S x ((c • X - Y)*(c • X - Y)) := by
  classical
  intro X
  let B := c • A - Y
  let μ := Measure.pi fun _ : ι => sunHaar 2
  let Z := fun r => total β S x (rotated U f r * B)
  have hi : Integrable Z μ := (joint_moment β S x U f B A ha).1
  have hz : (∫ r, Z r ∂μ) = total β S x (A * B) := (joint_moment β S x U f B A ha).2
  let F := (c • X - Y)*(c • X - Y)
  let b := total β S x (B*B) - 2*c*total β S x (A*B)
  have hl (r : ι → SUN 2) : p * (b + 2*c*Z r) ≤ total β S x F := by
    have hb : B*B - (2*c) • (A*B) + (2*c) • (rotated U f r * B) ≤
        (c • rotated U f r - Y)*(c • rotated U f r - Y) := by
      intro u
      change (c*A u - Y u)*(c*A u - Y u) - 2*c*(A u*(c*A u - Y u)) +
        2*c*(rotated U f r u*(c*A u - Y u)) ≤
        (c*rotated U f r u - Y u)*(c*rotated U f r u - Y u)
      linarith only [sq_nonneg (c * (rotated U f r u - A u))]
    have h := (mul_le_mul_of_nonneg_left (total_mono β S x hb) hp).trans (ht r)
    rw [map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hi' : Integrable (fun r => b + 2*c*Z r) μ := (integrable_const _).add (hi.const_mul _)
  have hu := integral_mono (hi'.const_mul p) (integrable_const (total β S x F)) hl
  rw [integral_const_mul, integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul, hz] at hu
  simp only [integral_const, probReal_univ, one_smul, b, sub_add_cancel] at hu
  exact hu

theorem square_total (β : ℝ) (S : Finset (Link L)) (x : Ω) (X Y : C(Ω, ℝ)) (c : ℝ) :
    total β S x ((c • X - Y)*(c • X - Y)) =
    c^2 * total β S x (X*X) + total β S x (Y*Y) - 2*c*total β S x (X*Y) := by
  have hf : (c • X - Y)*(c • X - Y) = (c^2) • (X*X) + Y*Y - (2*c) • (X*Y) := by
    ext u
    simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [hf, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Permitting an arbitrary dependence on the other links leaves a
single term to control, namely the mixed moment of the rotation average. -/
theorem joint_haar (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (U : C(Ω, ι → SUN 2)) (f : C(Ω × (ι → SUN 2), ℝ)) (Y : C(Ω, ℝ)) (p c : ℝ)
    (hp : 0 ≤ p) (hc : 0 < c) (he : 1-p ≤ c^2)
    (A : C(Ω, ℝ)) (ha : ∀ u, (∫ r, f (u, r) ∂(rotations ι)) = A u)
    (ht : ∀ r : ι → SUN 2, p * total β S x ((c • rotated U f r - Y)*(c • rotated U f r - Y)) ≤
      total β S x ((c • rotated U f 1 - Y)*(c • rotated U f 1 - Y))) :
    let X := rotated U f 1
    2 * total β S x (X*Y) ≤
      c * (total β S x (X*X) + total β S x (Y*Y)) + 2*p*total β S x (A*Y) := by
  intro X
  have hu := joint_square β S x U f Y p c hp A ha ht
  dsimp only at hu
  rw [square_total, square_total] at hu
  apply le_of_mul_le_mul_left _ hc
  linarith only [hu, mul_le_mul_of_nonneg_right he
    (total_nonneg β S x (Y*Y) (fun _ => mul_self_nonneg _)),
    mul_nonneg (mul_nonneg hp (sq_nonneg c))
      (total_nonneg β S x (A*A) (fun _ => mul_self_nonneg _))]

end R35.Twist
