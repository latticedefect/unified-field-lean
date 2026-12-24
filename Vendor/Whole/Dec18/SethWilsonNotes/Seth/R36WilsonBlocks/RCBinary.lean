import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCReflected

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

private theorem mean_affine_le (β : ℝ) (A : Finset (Link L)) (R B : C(Ω, ℝ)) (a u v : ℝ)
    (h : ∀ y, a * R y ≤ u + v * B y) (x : Ω) :
    a * conditionalMean β A R x ≤ u + v * conditionalMean β A B x := by
  let w := piece β (nearFaces A)
  have hw : 0 < refresh A w x := denom_pos β A x
  have hi (G : C(Ω, ℝ)) : Integrable (fun z => G (splice A x z)) H :=
    (pin A x G).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change a * (refresh A (R*w) x / refresh A w x) ≤ u + v * (refresh A (B*w) x / refresh A w x)
  rw [← mul_div_assoc, div_le_iff₀ hw, add_mul, mul_assoc v, div_mul_cancel₀ _ hw.ne']
  change a * (∫ z, (R*w) (splice A x z) ∂H) ≤
    u * (∫ z, w (splice A x z) ∂H) + v * (∫ z, (B*w) (splice A x z) ∂H)
  rw [← integral_const_mul, ← integral_const_mul u, ← integral_const_mul v,
    ← integral_add ((hi w).const_mul u) ((hi (B*w)).const_mul v)]
  refine integral_mono ((hi (R*w)).const_mul a)
    (((hi w).const_mul u).add ((hi (B*w)).const_mul v)) ?_
  intro z
  simpa only [ContinuousMap.mul_apply, add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right (h (splice A x z))
      (show 0 ≤ w (splice A x z) from (Real.exp_pos _).le)

/-- A nonnegative continuous majorant B suffices even when P drops below c-η. -/
theorem binary_schur (β : ℝ) (A : Finset (Link L)) (P B : C(Ω, ℝ)) {c η : ℝ}
    (hc : 2/5 < c) (hc' : c ≤ 1/2) (hη : 0 < η)
    (hp : ∀ x, P x ≤ 1) (hb : ∀ x, 0 ≤ B x)
    (hpb : ∀ x, P x ≤ c-η + (1-c+η)*B x)
    (hm : ∀ x, conditionalMean β A B x ≤ η*(c+3/2*c-1)/(3/2*c*(1-c+η))) :
    ∃ R : C(Ω, ℝ), (∀ x, (c+3/2*c-P x)*R x = 3/2*c) ∧
      (∀ x, conditionalMean β A R x ≤ 1) := by
  let l := 3/2*c
  have hl : 0 < l := by unfold l; linarith
  have hd : 0 < c+l-1 := by unfold l; linarith
  have hk : 0 < l*(1-c+η) := mul_pos hl (by linarith)
  have hd' (x : Ω) : 0 < c+l-P x := by linarith [hp x]
  let R : C(Ω, ℝ) := ⟨fun x => l / (c+l-P x),
    continuous_const.div (continuous_const.sub P.continuous) fun x => (hd' x).ne'⟩
  refine ⟨R, fun x => mul_div_cancel₀ _ (hd' x).ne', ?_⟩
  have h (y : Ω) : (l+η)*(c+l-1)*R y ≤ l*(c+l-1) + l*(1-c+η)*B y := by
    change (l+η)*(c+l-1)*(l/(c+l-P y)) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ (hd' y)]
    have h₁ := mul_le_mul_of_nonneg_left (hpb y) (mul_pos hl hd).le
    have h₂ := mul_le_mul_of_nonneg_left (hp y) (mul_nonneg hk.le (hb y))
    linear_combination h₁ + h₂
  intro x
  have h₃ := mean_affine_le β A R B _ _ _ h x
  have h₄ := (le_div_iff₀ hk).mp (hm x)
  refine le_of_mul_le_mul_left ?_ (mul_pos (add_pos hl hη) hd)
  linear_combination h₃ + h₄

end R35.Block

open scoped RealInnerProductSpace
namespace R35.Block
variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

private theorem split_pair (d : Fin 4) (β t : ℝ) (P g r U V : C(Ω, ℝ))
    (hp : ∀ x, P x = t * (g x)^2 + (r x)^2) :
    ⟪physical d β U,physical d β (P*V)⟫ =
      t * ⟪physical d β (g*U),physical d β (g*V)⟫ +
        ⟪physical d β (r*U),physical d β (r*V)⟫ := by
  have hi (Y Z : C(Ω, ℝ)) :
      Integrable (fun x => Y x * Z x * Real.exp (-wilsonAction 2 L β x)) (latticeHaar 2 L) :=
    ((Y.continuous.mul Z.continuous).mul (mass β).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [physical_entry, wilsonExpectation]
  rw [← mul_div_assoc, ← add_div, ← integral_const_mul,
    ← integral_add ((hi (g*U) (g*V)).const_mul t) (hi (r*U) (r*V))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ContinuousMap.mul_apply, hp]
  ring

private theorem sector_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (t a b : ℝ) (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b)
    (he : -t * ‖u‖ * ‖v‖ ≤ ⟪u,v⟫) :
    -(a^2*(t*‖u‖^2)+b^2*(t*‖v‖^2)) ≤ 2*a*b*⟪u,v⟫ := by
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*a*b by positivity),
    mul_nonneg ht (sq_nonneg (a*‖u‖-b*‖v‖))]

variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "Y" => LatticeConfig 2 (n*h)
local notation "A" => (mask (h := h) d)
local notation "J" => (physical (L := n*h) d β)

/-- One sector has a spatial bound t, the complementary sector costs only
Cauchy–Schwarz. No independence between the cutoff and the losses is used. -/
theorem split_cost (i j : Fin n) (hh : 2 ≤ h) {t : ℝ} (ht : 0 ≤ t)
    (P g r : C(Y, ℝ)) (hg : Supports (A i ∪ A j)ᶜ g)
    (he : ∀ x, (g x)^2+(r x)^2 = 1) (hp : ∀ x, P x = t*(g x)^2+(r x)^2)
    (hs : GoodSpatial d β (A i) (A j) t g) : LocalCost d β i j P P := by
  intro F a b ha hb U V
  have h₁ := sector_cost (J (g*U)) (J (g*V)) t a b ht ha hb
    (localized_loss d β i j hh ht g hg hs F)
  have h₂ := sector_cost (J (r*U)) (J (r*V)) 1 a b one_pos.le ha hb (by
    rw [neg_one_mul, neg_mul]
    exact neg_le.mp ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)))
  have h₃ := split_pair d β 1 1 g r U V (fun x => by
    rw [one_mul, he]; rfl)
  rw [one_mul, one_mul] at h₃
  rw [split_pair d β t P g r U U hp, split_pair d β t P g r V V hp, h₃]
  simp only [real_inner_self_eq_norm_sq]
  linarith only [h₁,h₂]

def quota (c η : ℝ) := η*(c+3/2*c-1)/(3/2*c*(1-c+η))

def RareSpatial (n h : ℕ) [NeZero (n*h)] (c η : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ Apart i j →
    ∃ g B : C(LatticeConfig 2 (n*h), ℝ),
      Supports (mask (h := h) d i ∪ mask (h := h) d j)ᶜ g ∧
      (∀ x, 0 ≤ B x) ∧ (∀ x, (g x)^2+B x=1) ∧
      GoodSpatial d β (mask (h := h) d i) (mask (h := h) d j) (c-η) g ∧
      (∀ x, conditionalMean β (mask (h := h) d (rescue i j)) B x ≤ quota c η) ∧
      (∀ x, conditionalMean β (mask (h := h) d (rescue j i)) B x ≤ quota c η)

theorem rare_averaged (hh : 2 ≤ h) {c η : ℝ} (hc : 2/5 < c) (hc' : c ≤ 1/2)
    (he : 0 < η) (he' : η ≤ c) (hr : RareSpatial d β n h c η) :
    AveragedTest d β n h c := by
  intro i j hij ha
  obtain ⟨g,B,hg,hb,hs,hgood,hl,hu⟩ := hr i j hij ha
  let P : C(Y, ℝ) := (c-η) • (g*g)+B
  let r : C(Y, ℝ) := ⟨fun x => Real.sqrt (B x), B.continuous.sqrt⟩
  have hr₂ (x : Y) : r x ^ 2 = B x := Real.sq_sqrt (hb x)
  have hP (x : Y) : P x = (c-η)*(g x)^2+B x := by rw [sq]; rfl
  have hle (x : Y) : P x ≤ 1 := by
    rw [hP, ← hs x]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (by linarith)) le_rfl
  have hlin (x : Y) : P x ≤ c-η + (1-c+η)*B x := by
    rw [hP, show (g x)^2 = 1-B x by linarith only [hs x]]
    exact le_of_eq (by ring)
  have hpay (k : Fin n) (hm : ∀ x, conditionalMean β (A k) B x ≤ quota c η) :
      RefreshCost d β k c P :=
    ⟨fun x => by linarith only [hc, hle x],
      binary_schur β (A k) P B hc hc' he hle hb hlin hm⟩
  refine ⟨P,P,split_cost d β i j hh (sub_nonneg.mpr he') P g r hg ?_ ?_ hgood,
    hpay _ hl, hpay _ hu⟩
  · intro x
    rw [hr₂, hs]
  · intro x
    rw [hr₂, hP]

/-- The uniform spatial criterion is a special case, with the same constant. -/
theorem averaged_of_pinned (hh : 2 ≤ h) {c : ℝ} (hc : 0 < c)
    (ht : PinnedTest d β n h c) : AveragedTest d β n h c := by
  let P : C(Y, ℝ) := ContinuousMap.const _ c
  have hpay (k : Fin n) : RefreshCost d β k c P := by
    refine ⟨fun x => ?_, 1, fun x => ?_, fun x => ?_⟩
    · change 0 < c+3/2*c-c
      linarith
    · change (c+3/2*c-c)*1=3/2*c
      ring
    · simp only [conditionalMean, one_mul, ContinuousMap.coe_mk]
      exact (div_self (denom_pos β (A k) x).ne').le
  intro i j hij ha
  refine ⟨P,P,split_cost d β i j hh hc.le P 1 0 (fun _ _ _ => rfl) ?_ ?_ ?_,
    hpay _, hpay _⟩
  · intro x
    norm_num
  · intro x
    simp [P]
  · exact fun x _ => ht i j hij ha x

theorem quota_value : quota (8/17) (1/34) = 1/76 := by norm_num [quota]

/-- A whole conditional slice of failures is fatal, however small its
unconditional probability. -/
theorem some_good (β : ℝ) (S : Finset (Link L)) (g B : C(Ω, ℝ)) (x : Ω)
    (hs : ∀ y, (g y)^2+B y=1) (hm : conditionalMean β S B x < 1) :
    ∃ u, g (splice S x u) ≠ 0 := by
  by_contra! hall
  let w := piece β (nearFaces S)
  have he (u : Ω) : (B*w) (splice S x u) = w (splice S x u) := by
    have hb := hs (splice S x u)
    rw [hall u] at hb
    rw [ContinuousMap.mul_apply, show B (splice S x u) = 1 by linarith, one_mul]
  have hr : refresh S (B*w) x = refresh S w x :=
    integral_congr_ae (ae_of_all _ he)
  change refresh S (B*w) x / refresh S w x < 1 at hm
  rw [hr, div_self (denom_pos β S x).ne'] at hm
  exact lt_irrefl _ hm

open Filter
namespace Reflected
/-- One explicit tradeoff, with W = H, one fixed positive margin and
the volume limit taken before refinement. -/
theorem rare_decay (M n : ℕ → ℕ → ℕ) (H s : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      RareSpatial 0 (β k) (n k v) (H k) (8/17) (1/34))
    (hF : ∀ᶠ k in atTop, ∀ᶠ v in atTop, InTimes 0 (fun p => p < s k*H k) (F k v))
    (hC : ∀ᶠ k in atTop, ∃ C : ℝ, ∀ᶠ v in atTop, sigmaW (β k) (F k v) ≤ C)
    {B : ℝ} (hB : ∀ᶠ k in atTop,
      limsup (fun v => connected (β k) (F k v) (H k) 0) atTop ≤ B) (m : ℕ) :
    let G := fun j k => limsup (fun v => connected (β k) (F k v) (H k) j) atTop
    0 ≤ limsup (G m) atTop ∧
      limsup (G m) atTop ≤ (16/25:ℝ)^m * limsup (G 0) atTop := by
  have ht' : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      AveragedTest 0 (β k) (n k v) (H k) (stepC ((1/16)/4^0)) := by
    filter_upwards [ht] with k hk
    filter_upwards [hk] with v hv
    rw [show stepC ((1/16)/4^0) = 8/17 by norm_num [stepC]]
    exact rare_averaged 0 (β k) (hh k) (by norm_num) (by norm_num)
      (by norm_num : (0:ℝ)<1/34) (by norm_num) hv
  have hsqrt : Real.sqrt (1/16) = 1/4 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hu := avg_reflected_refinement M n H (fun _ => 0) s β (by norm_num : (0:ℝ)<1/16)
    F hh hvol hL ht' hF hC (B := B) (by simpa only [pow_zero,one_mul] using hB) m
  simpa only [hsqrt, show (((1:ℝ)+1/4)⁻¹ ^ 2) = 16/25 by norm_num,
    pow_zero, one_mul] using hu
end Reflected

end R35.Block
