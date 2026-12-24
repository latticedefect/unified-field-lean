import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCCycle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCBridge
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCSchur

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "Ω" => LatticeConfig 2 (n*h)
local notation "K" => (exterior (n := n) (h := h) d β)
local notation "W" => Space (n*h)
local notation "A" => (mask (h := h) d)
local notation "J" => (physical (L := n*h) d β)

def fluctBlock (i : Fin n) (F : C(Ω, ℝ)) : C(Ω, ℝ) := F - conditionalMean β (A i) F

theorem loss_physical (i : Fin n) (F : C(Ω, ℝ)) :
    lossMap K i (J F) = J (fluctBlock d β i F) := by
  rw [fluctBlock, physical_sub]
  exact loss_fiber d β i F _ ((exterior_iff _ _ _).mpr (mean_outside _ _ _))
    (mean_fiber _ _ _)

/-- P is allowed to depend on the configuration but is shared by all inputs.
The two directions can use different coefficients. -/
def LocalCost (i j : Fin n) (P Q : C(Ω, ℝ)) : Prop :=
  ∀ (F : C(Ω, ℝ)) (a b : ℝ), 0 < a → 0 < b →
    let U := fluctBlock d β i F
    let V := fluctBlock d β j F;
    -(a^2 * ⟪J U,J (P*U)⟫ + b^2 * ⟪J V,J (Q*V)⟫) ≤ 2*a*b*⟪J U,J V⟫

def RefreshCost (k : Fin n) (c : ℝ) (P : C(Ω, ℝ)) : Prop :=
  (∀ x, 0 < c+3/2*c-P x) ∧ ∃ R : C(Ω, ℝ),
    (∀ x, (c+3/2*c-P x)*R x = 3/2*c) ∧ (∀ x, conditionalMean β (A k) R x ≤ 1)

def AveragedTest (n h : ℕ) [NeZero (n*h)] (c : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ Apart i j →
    ∃ P Q : C(LatticeConfig 2 (n*h), ℝ), LocalCost d β i j P Q ∧
      RefreshCost d β (rescue i j) c P ∧ RefreshCost d β (rescue j i) c Q

theorem refresh_pay (i k : Fin n) {c : ℝ} (hc : 0 ≤ c)
    (P : C(Ω, ℝ)) (hp : RefreshCost d β k c P)
    (F : C(Ω, ℝ)) :
    let U := fluctBlock d β i F
    ⟪J U,J (P*U)⟫ ≤ c*‖lossMap K i (J F)‖^2 +
      3/2*c*‖lossMap K k (lossMap K i (J F))‖^2 := by
  intro U
  obtain ⟨hp,R,hR,hm⟩ := hp
  rw [loss_physical, loss_physical]
  exact schur_energy d β (A k) U P R (by positivity) hp hR hm

theorem averaged_compensated {c : ℝ} (hc : 0 ≤ c) (ht : AveragedTest d β n h c) :
    Compensated K c := by
  intro i j hij ha x a b ha' hb'
  obtain ⟨P,Q,hpq,hp,hq⟩ := ht i j hij ha
  let S := {z : W | -(c * ((a * ‖lossMap K i z‖)^2 + (b * ‖lossMap K j z‖)^2) +
      (3/2*c) * ((a * ‖lossMap K (rescue i j) (lossMap K i z)‖)^2 +
        (b * ‖lossMap K (rescue j i) (lossMap K j z)‖)^2)) ≤
      2*a*b*⟪lossMap K i z, lossMap K j z⟫}
  have hs : IsClosed S := by
    unfold S
    apply isClosed_le <;> fun_prop
  refine closure_minimal (s := Set.range J) ?_ hs (physical_dense d β x)
  rintro _ ⟨F,rfl⟩
  have he := hpq F a b ha' hb'
  have hu := mul_le_mul_of_nonneg_left (refresh_pay d β i (rescue i j) hc P hp F) (sq_nonneg a)
  have hv := mul_le_mul_of_nonneg_left (refresh_pay d β j (rescue j i) hc Q hq F) (sq_nonneg b)
  simp only [Set.mem_ofPred_eq, S, mul_pow]
  change -(a^2 * ⟪J (fluctBlock d β i F),J (P*fluctBlock d β i F)⟫ + b^2 * ⟪J (fluctBlock d β j F),J (Q*fluctBlock d β j F)⟫) ≤ 2*a*b*⟪J (fluctBlock d β i F),J (fluctBlock d β j F)⟫ at he
  conv_rhs at he => rw [← loss_physical d β i F, ← loss_physical d β j F]
  linarith only [he, hu, hv]

theorem wilson_far (hn : 8 ≤ n) (hh : 2 ≤ h) : FarSquare K := by
  intro i j ha x
  rw [real_inner_comm]
  exact separated_square d β hn hh ha.symm x

end R35.Block

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Apply Cauchy–Schwarz after subtracting the component parallel to y.
The estimate works for either half of an orthogonal splitting of y. -/
private theorem specific_gram (y u v a b : E) (hy : 0 < ‖y‖ ^ 2)
    (hu : ⟪u,y⟫ = ‖u‖ ^ 2) (hv : ⟪v,y⟫ = ‖v‖ ^ 2)
    (ha : ‖y‖ ^ 2 = ‖u‖ ^ 2 + ‖a‖ ^ 2)
    (hb : ‖y‖ ^ 2 = ‖v‖ ^ 2 + ‖b‖ ^ 2) :
    ‖u‖ * ‖v‖ * (‖u‖ * ‖v‖ - ‖a‖ * ‖b‖) ≤ ‖y‖ ^ 2 * ⟪u,v⟫ := by
  let f (z : E) := ‖y‖ ^ 2 • z - ‖z‖ ^ 2 • y
  have hn (z w : E) (hz : ⟪z,y⟫ = ‖z‖ ^ 2) (hw : ‖y‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2) :
      ‖f z‖ = ‖y‖ * ‖z‖ * ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    simp only [f, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hz]
    linear_combination ‖y‖ ^ 2 * ‖z‖ ^ 2 * hw
  have hv' : ⟪y,v⟫ = ‖v‖ ^ 2 := by rw [real_inner_comm, hv]
  have hs := (neg_le_abs ⟪f u, f v⟫).trans (abs_real_inner_le_norm _ _)
  rw [hn u a hu ha, hn v b hv hb] at hs
  simp only [f, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hu, hv', real_inner_self_eq_norm_sq] at hs
  refine le_of_mul_le_mul_left ?_ hy
  linarith only [hs]

end

/-- Only the two projections of this particular input need the angle bound. -/
theorem specific_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U V : Submodule ℝ E) [CompleteSpace U] [CompleteSpace V]
    (y : E) {c : ℝ} (hc : 0 ≤ c)
    (hpq : ⟪U.starProjection y, V.starProjection y⟫ ≤ c * ‖U.starProjection y‖ * ‖V.starProjection y‖) :
    -c * ‖Uᗮ.starProjection y‖ * ‖Vᗮ.starProjection y‖ ≤
      ⟪Uᗮ.starProjection y, Vᗮ.starProjection y⟫ := by
  by_cases hz : y = 0
  · simp [hz]
  have hpos := pow_pos (norm_pos_iff.mpr hz) 2
  let p := U.starProjection y
  let q := V.starProjection y
  let a := Uᗮ.starProjection y
  let b := Vᗮ.starProjection y
  change ⟪p, q⟫ ≤ c * ‖p‖ * ‖q‖ at hpq
  have ha : ‖y‖ ^ 2 = ‖p‖ ^ 2 + ‖a‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection y U
  have hb : ‖y‖ ^ 2 = ‖q‖ ^ 2 + ‖b‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection y V
  have hdiff : ‖p‖ * ‖q‖ - ‖a‖ * ‖b‖ ≤ c * ‖y‖ ^ 2 := by
    rcases (mul_nonneg (norm_nonneg p) (norm_nonneg q)).eq_or_lt with hzero | hlt
    · rw [← hzero]
      exact (sub_nonpos.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (mul_nonneg hc hpos.le)
    refine le_of_mul_le_mul_left ?_ hlt
    refine (specific_gram y p q a b hpos (U.re_inner_starProjection_eq_normSq y)
      (V.re_inner_starProjection_eq_normSq y) ha hb).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hpq hpos.le]
  change -c * ‖a‖ * ‖b‖ ≤ ⟪a,b⟫
  refine le_of_mul_le_mul_left ?_ hpos
  have hab := specific_gram y a b p q hpos (Uᗮ.re_inner_starProjection_eq_normSq y)
    (Vᗮ.re_inner_starProjection_eq_normSq y) (ha.trans (add_comm _ _)) (hb.trans (add_comm _ _))
  linarith only [hab, mul_le_mul_of_nonneg_left hdiff (mul_nonneg (norm_nonneg a) (norm_nonneg b))]

theorem mean_factors {L : ℕ} [NeZero L] (β : ℝ) (A : Finset (Link L))
    (g F : C(LatticeConfig 2 L, ℝ)) (hg : Supports Aᶜ g) :
    conditionalMean β A (g*F) = g * conditionalMean β A F := by
  let w := piece β (nearFaces A)
  ext x
  change refresh A (g*F*w) x / refresh A w x = g x * (refresh A (F*w) x / refresh A w x)
  rw [mul_assoc, pull A g _ hg, ContinuousMap.mul_apply, mul_div_assoc]

end R35.Block

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
namespace R35.Block
variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "Y" => LatticeConfig 2 (n*h)
local notation "K" => (exterior (n := n) (h := h) d β)
local notation "A" => (mask (h := h) d)
local notation "J" => (physical (L := n*h) d β)

private theorem factor_loss (i : Fin n) (g F : C(Y, ℝ))
    (hg : Supports (A i)ᶜ g) :
    lossMap K i (J (g*F)) = J (g*fluctBlock d β i F) := by
  rw [loss_physical, fluctBlock, mean_factors β _ g F hg, fluctBlock, mul_sub]

private theorem projection_mean (i : Fin n) [CompleteSpace (K i)] (F : C(Y, ℝ)) :
    (K i).starProjection (J F) = J (conditionalMean β (A i) F) := by
  have he := loss_physical d β i F
  rw [lossMap, Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply, fluctBlock, physical_sub] at he
  exact sub_right_inj.mp he

/-- The spatial angle is needed only on pairs of boundaries with g nonzero.
The two losses are multiplied by the same common-exterior cutoff g. -/
theorem localized_loss (i j : Fin n) (hh : 2 ≤ h) {c : ℝ} (hc : 0 ≤ c)
    (g : C(Y, ℝ)) (hg : Supports (A i ∪ A j)ᶜ g)
    (ht : GoodSpatial d β (A i) (A j) c g) (F : C(Y, ℝ)) :
    let u := J (g*fluctBlock d β i F)
    let v := J (g*fluctBlock d β j F);
    -c * ‖u‖ * ‖v‖ ≤ ⟪u,v⟫ := by
  let S := A i ∪ A j
  let X := g*F
  let M := conditionalMean β S X
  let Z := X-M
  let p := conditionalMean β (A i) Z
  let q := conditionalMean β (A j) Z
  let : CompleteSpace (K i) := IsClosed.completeSpace_coe
    (hs := Submodule.isClosed_topologicalClosure _)
  let : CompleteSpace (K j) := IsClosed.completeSpace_coe
    (hs := Submodule.isClosed_topologicalClosure _)
  have ls : Sᶜ ⊆ (A i)ᶜ :=
    fun _ hk => Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hk (Finset.mem_union_left _ h)
  have rs : Sᶜ ⊆ (A j)ᶜ :=
    fun _ hk => Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hk (Finset.mem_union_right _ h)
  have hg₁ : Supports (A i)ᶜ g := fun x y he => hg x y fun k hk => he k (ls hk)
  have hg₂ : Supports (A j)ᶜ g := fun x y he => hg x y fun k hk => he k (rs hk)
  have hz : VanishAt g X := by
    intro x hx
    simp only [X, ContinuousMap.mul_apply, hx, zero_mul]
  have hq : VanishAt g q := by
    refine vanish_mean β _ hg₂ ?_
    intro x hx
    rw [show Z = X-M from rfl, ContinuousMap.sub_apply, hz x hx,
      show M x = 0 from vanish_mean β S hg hz x hx, sub_zero]
  have hq' := localized_gain d β (A i) (A j) hc g hg (good_quiet d β i j hh g hg ht)
    q (mean_outside _ _ _) hq
  have hcent : CenteredOff d β S p := by
    intro H hH
    unfold p
    rw [← mean_pair d β (A i) H Z (fun x y he => hH x y fun k hk => he k (ls hk))]
    unfold Z
    rw [physical_sub, inner_sub_right]
    exact sub_eq_zero.mpr (mean_pair d β S H X hH)
  have hpair : ⟪J p,J q⟫ ≤ c * ‖J p‖ * ‖J q‖ := by
    let N := conditionalMean β S q
    have he : ⟪J p,J N⟫ = 0 := by rw [real_inner_comm]; exact hcent N (mean_outside _ _ _)
    rw [mean_pair d β (A i) p q (mean_outside _ _ _)]
    calc
      _ = ⟪J p, J (conditionalMean β (A i) q - N)⟫ := by rw [physical_sub,inner_sub_right,he,sub_zero]
      _ ≤ _ := (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hq'
        (norm_nonneg (J p))).trans_eq (by ring))
  have hpq : ⟪(K i).starProjection (J Z), (K j).starProjection (J Z)⟫ ≤
      c * ‖(K i).starProjection (J Z)‖ * ‖(K j).starProjection (J Z)‖ := by
    rw [projection_mean, projection_mean]
    exact hpair
  have ha := specific_angle (K i) (K j) (J Z) hc hpq
  change -c * ‖lossMap K i (J Z)‖ * ‖lossMap K j (J Z)‖ ≤
    ⟪lossMap K i (J Z), lossMap K j (J Z)⟫ at ha
  have hm : J M ∈ K i ⊓ K j := outside_union d β i j X
  unfold Z at ha
  rw [physical_sub, map_sub, map_sub, loss_zero K i hm.1, loss_zero K j hm.2,
    sub_zero, sub_zero, show X = g*F from rfl, factor_loss d β i g F hg₁, factor_loss d β j g F hg₂] at ha
  exact ha
end R35.Block
