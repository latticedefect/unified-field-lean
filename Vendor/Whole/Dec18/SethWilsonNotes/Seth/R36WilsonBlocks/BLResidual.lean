import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BLWilson

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist
open R35.Twist.Binary

variable {n h : ℕ} [NeZero (n*h)]
local notation "Λ" => LatticeConfig 2 (n*h)

/-- A schedule may depend on the pin but precedes the row observables. -/
def cutBudget (β : ℝ) (h : ℕ) {n : ℕ} [NeZero (n*h)] (i j : Fin n)
    (x : LatticeConfig 2 (n*h)) : Prop :=
  let A := mask (h:=h) 0 i
  let B := mask (h:=h) 0 j
  ∃ (d : ℕ) (K : ℕ → ℕ) (δ t r : ℕ → ℝ), Monotone K ∧ K d + 2 < h ∧
    (∏ a ∈ Finset.range d, (1-r a)) ≤ (15/34:ℝ)^2 ∧
    ∀ a < d, 0 ≤ t a ∧ t a < 1 ∧ 0 ≤ r a ∧ r a*(1-(t a)^2) ≤ t a*(δ a-t a) ∧
      RowCuts β (A ∪ B) B x (cutTime h j (K a)) (cutTime h j (K (a+1))) (δ a)

theorem half_cuts (β : ℝ) (i j : Fin n) (x : Λ) (K : ℕ → ℕ)
    (hk : Monotone K) (hd : K 24 + 2 < h)
    (hc : ∀ a < 24, RowCuts β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) (mask (h:=h) 0 j)
      x (cutTime h j (K a)) (cutTime h j (K (a+1))) (1/2)) :
    cutBudget β h i j x := by
  refine ⟨24,K,fun _ => 1/2,fun _ => 1/4,fun _ => 1/15,hk,hd,?_,?_⟩
  · rw [Finset.prod_const,Finset.card_range]
    norm_num
  intro a ha
  exact ⟨by norm_num,by norm_num,by norm_num,by norm_num,hc a ha⟩

/-- No assumption on the loss of an individual link or on the ability
to construct a measure-preserving update. -/
theorem cut_sign (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (hb : cutBudget β h i j x) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → signedPair β S (15/34) X Y x ≤ 0 := by
  intro A B S hx hy hq hz
  by_contra! hbad
  obtain ⟨d,K,δ,t,r,hk,hd,hs,hm⟩ := hb
  let Q := fun a => rowPred β S (B \ A) x X (K a)
  let E := fun a => total β S x (Q a * Q a)
  obtain ⟨hr,_,_⟩ := row_obstruction β hn hh i j ha hord x X Y d K hk hd hx hy hq hz hbad
  have hp (a : ℕ) (hu : a ≤ d) : 0 < E a := (hr a hu).2.2.2
  have hbound (k : ℕ) (hu : k ≤ d) : E k ≤ (∏ a ∈ Finset.range k, (1-r a)) * E 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < d := hu
      obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := hr k hk'.le
      obtain ⟨hv₁,hv₂,hv₃,_⟩ := hr (k+1) hu
      obtain ⟨ht,ht',hr',hpr,hcuts⟩ := hm k hk'
      have hle : r k * E k ≤ E k - E (k+1) :=
        rowLaw_loss β S x (Q k) (Q (k+1)) hu₃ (row_cov β S (B \ A) x X (hk (Nat.le_succ k)))
          (hcuts _ _ hu₁ hu₂ hu₃ hv₁ hv₂ hv₃) ht ht' hr' hpr
      have hstep : E (k+1) ≤ (1-r k)*E k := by linarith only [hle]
      have hpos : 0 ≤ 1-r k := by
        by_contra! hneg
        exact (hp _ hu).not_ge (hstep.trans (mul_nonpos_of_nonpos_of_nonneg hneg.le
          (hp k hk'.le).le))
      rw [Finset.prod_range_succ,mul_comm _ (1-r k),mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left (ih hk'.le) hpos)
  have hu : E d ≤ (15/34:ℝ)^2 * total β S x (X*X) :=
    (hbound d le_rfl).trans ((mul_le_mul_of_nonneg_right hs (hp 0 (Nat.zero_le d)).le).trans
      (mul_le_mul_of_nonneg_left (row_ceiling β S (B \ A) x X (K 0)) (sq_nonneg _)))
  exact (row_floor β hn hh i j ha x X Y (K d) (by omega) hy hbad).not_ge hu

/-- Keep the original exterior test and its quantifier order. Orient the
conditioning from the earlier-exclusive side in either ordering. -/
def CutCriterion (β : ℝ) (n h : ℕ) [NeZero (n*h)] : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ Apart i j →
    ∃ a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ, ∀ x : LatticeConfig 2 (n*h),
    (∀ d : Fin 3, score (a d) (mid h (rescue i j)) (mid h (rescue j i))
        (axisConfig (view d) x) < level β ^ (n*h*(n*h))) →
    let S := mask (h:=h) 0 i ∪ mask (h:=h) 0 j
    if j.val.succ = i.val ∨ j.val.succ = n + i.val then cutBudget β h i j (onCollar S x)
    else cutBudget β h j i (onCollar S x)

theorem residual_of_cuts (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (hr : CutCriterion β n h) :
    Residual β n h := by
  intro i j hij ha
  obtain ⟨a,hgood⟩ := hr i j hij ha
  refine ⟨a,?_⟩
  intro x hg U V hu hv hqu hqv S hzu hzv
  have hb := hgood x hg
  dsimp only at hb
  split at hb
  · next h => exact cut_sign β hn hh i j ha h _ hb U V hu hv hqu hzu
  · next hnot =>
      have ho : i.val.succ = j.val ∨ i.val.succ = n + j.val := by
        unfold Apart at ha
        omega
      have ht := cut_sign β hn hh j i (fun he => ha he.symm) ho (onCollar S x) hb V U
      dsimp only at ht
      rw [Finset.union_comm (mask (h:=h) 0 j) (mask (h:=h) 0 i)] at ht
      have hw := ht hv hu hqv hzv
      unfold signedPair at hw ⊢
      rw [mul_comm V U,add_comm (conditionalMean _ _ (V*V) _)] at hw
      exact hw

/-- Volume first. The original observable hypotheses remain explicit. -/
theorem cut_decay (M n : ℕ → ℕ → ℕ) (H s : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      CutCriterion (β k) (n k v) (H k))
    (hF : ∀ᶠ k in atTop, ∀ᶠ v in atTop, InTimes 0 (fun p => p < s k*H k) (F k v))
    (hC : ∀ᶠ k in atTop, ∃ C : ℝ, ∀ᶠ v in atTop, sigmaW (β k) (F k v) ≤ C)
    {B : ℝ} (hB : ∀ᶠ k in atTop,
      limsup (fun v => connected (β k) (F k v) (H k) 0) atTop ≤ B) (m : ℕ) :
    let G := fun j k => limsup (fun v => connected (β k) (F k v) (H k) j) atTop
    0 ≤ limsup (G m) atTop ∧
      limsup (G m) atTop ≤ (16/25:ℝ)^m * limsup (G 0) atTop := by
  refine residual_decay M n H s β F hh hvol hL ?_ hF hC hB m
  filter_upwards [ht] with k hk
  filter_upwards [hk,volume_quota (β k) (H k) (hh k) (M k) (n k) (hvol k) (hL k)]
    with v hv hq
  exact residual_of_cuts (β k) hq.1 (hh k) hv


/-- A bad interaction has a highly predictable minority event on the
actual predictor sequence, for any prescribed partition with a large
enough sum of squared tolerances. -/
theorem cheap_step (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) (d : ℕ) (K : ℕ → ℕ) (hk : Monotone K) (hd : K d + 2 < h)
    (δ : ℕ → ℝ) (hδ : ∀ a < d, 0 ≤ δ a ∧ δ a ≤ 1)
    (hs : -4 * Real.log ((15/34:ℝ)^2) ≤ ∑ a ∈ Finset.range d, (δ a)^2) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := fun a => rowPred β S (B \ A) x X (K a)
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < d, ¬ Cuts (rowLaw β S x) (pin S x (Q a)) (pin S x (Q (a+1))) (δ a) := by
  intro A B S Q hx hy hq hz hbad
  let E := fun a => total β S x (Q a * Q a)
  obtain ⟨hr,_,hl⟩ := row_obstruction β hn hh i j ha hord x X Y d K hk hd hx hy hq hz hbad
  by_contra! hc
  have hstep (a : ℕ) (ha' : a ∈ Finset.range d) :
      (δ a)^2 ≤ 4*((E a - E (a+1))/E a) := by
    have had := Finset.mem_range.mp ha'
    obtain ⟨_,_,hu,hp⟩ := hr a had.le
    obtain ⟨h0,h1⟩ := hδ a had
    have hbound : ((δ a)^2/4) * E a ≤ E a - E (a+1) := by
      apply rowLaw_loss β S x (Q a) (Q (a+1)) hu (row_cov β S (B \ A) x X
        (hk (Nat.le_succ a))) (hc a had) (t := δ a / 2)
      · linarith
      · linarith
      · positivity
      · linarith only [sq_nonneg ((δ a)^2)]
    linarith only [(le_div_iff₀ hp).mpr hbound]
  have hu := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hu
  have ht : (∑ a ∈ Finset.range d, (δ a)^2) <
      4 * -Real.log ((15/34:ℝ)^2) :=
    hu.trans_lt (mul_lt_mul_of_pos_left hl (by norm_num))
  linarith only [hs,ht]

/-- One and the same positive-mass event and classifier defeat every
Haar-preserving change fixing the classifier. A change may use all other
links, and need not preserve the action or the value of the later probe. -/
theorem binary_obstruction (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) (d : ℕ) (K : ℕ → ℕ) (hk : Monotone K) (hd : K d + 2 < h)
    (δ : ℕ → ℝ) (hδ : ∀ a < d, 0 ≤ δ a ∧ δ a ≤ 1)
    (hs : -4 * Real.log ((15/34:ℝ)^2) ≤ ∑ a ∈ Finset.range d, (δ a)^2) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := fun a => rowPred β S (B \ A) x X (K a)
    let H₀ := latticeHaar 2 (n*h)
    let μ := rowLaw β S x
    let w := fun z => ENNReal.ofReal (pin S x (mass β) z)
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < d, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ b c : ℝ,
      let D := {z | b < σ * pin S x (Q a) z}
      let F := {z | c < σ * pin S x (Q (a+1)) z}
      0 < μ.real D ∧ 2 * μ.real D ≤ μ.real Set.univ ∧
      errorMass μ D F < δ a * μ.real D ∧
      ∀ g : Λ → Λ, MeasurePreserving g H₀ H₀ →
        (∀ z, g z ∈ F ↔ z ∈ F) → crossing H₀ w D g < δ a * μ.real D := by
  intro A B S Q H₀ μ w hx hy hq hz hbad
  obtain ⟨a,ha',hs'⟩ := cheap_step β hn hh i j ha hord x X Y d K hk hd δ hδ hs hx hy hq hz hbad
  have hu := (pin S x (Q a)).continuous.measurable
  have hv := (pin S x (Q (a+1))).continuous.measurable
  have hw : Measurable w := (pin S x (mass β)).continuous.measurable.ennreal_ofReal
  let _ : IsFiniteMeasure (H₀.withDensity w) := rowLaw_finite β S x
  rcases not_and_or.mp hs' with hh' | hh'
  · refine ⟨a,ha',1,Or.inl rfl,?_⟩
    simp only [one_mul]
    exact failed_upper H₀ w hw hu hv hh'
  · refine ⟨a,ha',-1,Or.inr rfl,?_⟩
    simp only [neg_one_mul]
    exact failed_upper H₀ w hw hu.neg hv.neg hh'

end R35.Twist

namespace R35.Twist
namespace Binary
open scoped ENNReal

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

theorem swap_preserves (T : Finset (Link L)) :
    MeasurePreserving (exchange T) (pairHaar L) (pairHaar L) := by
  refine ⟨(exchange_cont T).measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (exchange_cont T).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact exchange_integral T _ f.continuous

def twin (S : Finset (Link L)) (x : Ω) (p : Pair L) : Pair L :=
  (splice S x p.1,splice S x p.2)

omit [NeZero L] in
theorem twin_swap (S T : Finset (Link L)) (x : Ω) (p : Pair L) :
    twin S x (exchange T p) = exchange T (twin S x p) := by
  apply Prod.ext <;> funext z d <;> by_cases h : (z,d) ∈ S <;>
    by_cases ht : (z,d) ∈ T <;> simp [twin,exchange,splice,h,ht]

omit [NeZero L] in
theorem twin_cont (S : Finset (Link L)) (x : Ω) : Continuous (twin S x) := by
  have hc : Continuous (fun z : Ω => splice S x z) :=
    ((exchange_cont S).comp (continuous_const.prodMk continuous_id)).fst
  exact (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)

theorem twin_density (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (D : Set (Pair L)) (hd : MeasurableSet D) (f : Pair L → ℝ) :
    (∫ p in D, f p ∂(rowLaw β S x).prod (rowLaw β S x)) =
    ∫ p in D, Real.exp (exponent β (twin S x p)) * f p ∂pairHaar L := by
  let w := fun z => ENNReal.ofReal (pin S x (mass β) z)
  have hm : Measurable w := (pin S x (mass β)).continuous.measurable.ennreal_ofReal
  have hp : Measurable (fun p : Pair L => w p.1 * w p.2) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  unfold rowLaw
  rw [prod_withDensity hm hm, setIntegral_withDensity_eq_setIntegral_toReal_smul hp
    (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) f hd]
  apply integral_congr_ae
  filter_upwards with p
  change (w p.1 * w p.2).toReal * f p = _
  have he (z : Ω) : (w z).toReal = Real.exp (-wilsonAction 2 L β (splice S x z)) :=
    ENNReal.toReal_ofReal (Real.exp_pos _).le
  rw [ENNReal.toReal_mul,he,he,← Real.exp_add]
  rfl

/-- The swap changes the full paired Wilson density by an exponential of
the signed boundary field, with no estimate on the number of plaquettes. -/
theorem swap_integral (β : ℝ) (S T : Finset (Link L)) (x : Ω)
    (D : Set (Pair L)) (hd : MeasurableSet D) :
    let ν := (rowLaw β S x).prod (rowLaw β S x)
    (∫ p in exchange T ⁻¹' D, Real.exp (-2 * field β T (twin S x p)) ∂ν) = ν.real D := by
  intro ν
  let F := fun p : Pair L => Real.exp (exponent β (twin S x p))
  have hf : Continuous F := Real.continuous_exp.comp ((continuous_exponent β).comp (twin_cont S x))
  have hm := setIntegral_map (μ := pairHaar L) hd hf.aestronglyMeasurable
    (exchange_cont T).measurable.aemeasurable
  rw [(swap_preserves T).map_eq] at hm
  have he : (∫ p in D, (1:ℝ) ∂ν) = ν.real D := by rw [setIntegral_const, smul_eq_mul,mul_one]
  rw [← he, twin_density β S x _ (hd.preimage (exchange_cont T).measurable),
    twin_density β S x _ hd]
  simp only [mul_one]
  refine Eq.trans ?_ hm.symm
  apply integral_congr_ae
  filter_upwards with p
  unfold F
  rw [twin_swap, ← Real.exp_add,field]
  congr 1
  ring


theorem odds_arith (a c e f δ : ℝ) (ha : 0 < a) (hac : a ≤ c)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hd : δ ≤ 1) (h : e + f < δ*a) :
    (2-δ)^2 * (e*f) < δ^2 * ((a-e)*(c-f)) := by
  have hδ : 0 < δ := pos_of_mul_pos_left (by linarith : 0 < δ*a) ha.le
  have h₁ : 0 < δ^2*a^2 - 4*(e*f) := by
    linarith only [mul_pos (sub_pos.mpr h) (show 0 < δ*a+(e+f) by positivity),
      sq_nonneg (e-f)]
  have hae : 0 ≤ a-e := by linarith only [h, hf, mul_le_mul_of_nonneg_right hd ha.le]
  have h₂ : 0 < (a-e)*(c-f) - ((1-δ)*a^2 + e*f) := by
    linarith only [mul_pos ha (sub_pos.mpr h),mul_nonneg hae (sub_nonneg.mpr hac)]
  linarith only [mul_nonneg (sub_nonneg.mpr hd) h₁.le, mul_pos (sq_pos_of_pos hδ) h₂]

theorem error_odds {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (A B : Set α) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hp : 0 < μ.real A) (half : 2 * μ.real A ≤ μ.real Set.univ)
    {δ : ℝ} (hd : δ ≤ 1) (h : errorMass μ A B < δ * μ.real A) :
    (2-δ)^2 * (μ.real (B \ A) * μ.real (A \ B)) <
      δ^2 * (μ.real (A ∩ B) * μ.real (Aᶜ ∩ Bᶜ)) := by
  have he : (A ∪ B) \ (A ∩ B) = (A \ B) ∪ (B \ A) := by ext; simp; tauto
  have hj : Disjoint (A \ B) (B \ A) := Set.disjoint_left.mpr fun _ h k => h.2 k.1
  unfold errorMass at h
  rw [he,measureReal_union hj (hb.diff ha)] at h
  have hc : μ.real A ≤ μ.real Aᶜ := by rw [measureReal_compl ha]; linarith
  have ht := odds_arith _ _ _ _ _ hp hc measureReal_nonneg measureReal_nonneg hd h
  have h₁ : μ.real A - μ.real (A \ B) = μ.real (A ∩ B) := by
    linarith only [measureReal_sdiff_add_inter (μ := μ) (s := A) hb]
  have h₂ : μ.real Aᶜ - μ.real (B \ A) = μ.real (Aᶜ ∩ Bᶜ) := by
    have hh := measureReal_sdiff_add_inter (μ := μ) (s := Aᶜ) hb.compl
    rw [show Aᶜ \ Bᶜ = B \ A by ext; simp; tauto] at hh
    linarith
  rwa [h₁,h₂,mul_comm (μ.real (A \ B))] at ht

def Reads (T : Finset (Link L)) (A : Set Ω) : Prop :=
  ∀ u v : Ω, (∀ e ∈ T, u e.1 e.2 = v e.1 e.2) → (u ∈ A ↔ v ∈ A)

theorem error_preimage (T : Finset (Link L)) {A B : Set Ω} (ha : Reads T A) (hb : Reads Tᶜ B) :
    exchange T ⁻¹' ((B \ A) ×ˢ (A \ B)) = (A ∩ B) ×ˢ (Aᶜ ∩ Bᶜ) := by
  ext p
  have h₁ := ha (exchange T p).1 p.2 (fun _ h => if_pos h)
  have h₂ := ha (exchange T p).2 p.1 (fun _ h => if_pos h)
  have h₃ := hb (exchange T p).1 p.1 (fun _ h => if_neg (Finset.mem_compl.mp h))
  have h₄ := hb (exchange T p).2 p.2 (fun _ h => if_neg (Finset.mem_compl.mp h))
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_sdiff, Set.mem_inter_iff,
    Set.mem_compl_iff, h₁, h₂, h₃, h₄]
  tauto

/-- Every separating exchange has exactly the same unnormalized moment.
There is no independence gain from counting such separators. -/
theorem odds_identity (β : ℝ) (S T : Finset (Link L)) (x : Ω) (A B : Set Ω)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hA : Reads T A) (hB : Reads Tᶜ B) :
    let μ := rowLaw β S x
    let ν := μ.prod μ
    (∫ p in (A ∩ B) ×ˢ (Aᶜ ∩ Bᶜ), Real.exp (-2 * field β T (twin S x p)) ∂ν) =
      μ.real (B \ A) * μ.real (A \ B) := by
  intro μ ν
  have ht := swap_integral β S T x _ ((hb.diff ha).prod (ha.diff hb))
  dsimp only at ht
  rw [error_preimage T hA hB, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul] at ht
  exact ht

/-- A cheap classification forces suppression of the *full* signed
exponential moment across every separating sheet of links. -/
theorem small_moment (β : ℝ) (S T : Finset (Link L)) (x : Ω) (A B : Set Ω)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hA : Reads T A) (hB : Reads Tᶜ B)
    {δ : ℝ} (hd : δ ≤ 1) :
    let μ := rowLaw β S x
    let ν := μ.prod μ
    let D := (A ∩ B) ×ˢ (Aᶜ ∩ Bᶜ)
    0 < μ.real A → 2 * μ.real A ≤ μ.real Set.univ → errorMass μ A B < δ * μ.real A →
      (2-δ)^2 * (∫ p in D, Real.exp (-2 * field β T (twin S x p)) ∂ν) < δ^2 * ν.real D := by
  intro μ ν D hp hh h
  have ht := odds_identity β S T x A B ha hb hA hB
  dsimp only at ht
  unfold D ν μ
  rw [ht]
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  exact error_odds _ _ _ ha hb hp hh hd h

/-- Integrated tangent line, preserving the sign of the entire boundary. -/
theorem log_barrier (β : ℝ) (S T : Finset (Link L)) (x : Ω) (D : Set (Pair L))
    {b : ℝ} (hb : 0 < b) :
    let ν := (rowLaw β S x).prod (rowLaw β S x)
    b * (∫ p in D, Real.exp (-2 * field β T (twin S x p)) ∂ν) < ν.real D →
      Real.log b * ν.real D < 2 * ∫ p in D, field β T (twin S x p) ∂ν := by
  intro ν h
  let f := fun p => field β T (twin S x p)
  have hcont : Continuous f :=
    (((continuous_exponent β).sub ((continuous_exponent β).comp (exchange_cont T))).div_const
      (2:ℝ)).comp (twin_cont S x)
  have hi := cInt (ν.restrict D) hcont
  have he : (∫ p in D, (Real.log b + 1) - 2 * f p ∂ν) < ν.real D := by
    refine lt_of_le_of_lt ?_ h
    rw [← integral_const_mul]
    refine integral_mono ((integrable_const _).sub (hi.const_mul _))
      (cInt _ (show Continuous (fun p => b * Real.exp (-2 * f p)) by fun_prop)) ?_
    intro p
    have ht := Real.add_one_le_exp (Real.log b + -2 * f p)
    rw [Real.exp_add,Real.exp_log hb] at ht
    linarith only [ht]
  rw [integral_sub (integrable_const _) (hi.const_mul _), setIntegral_const,smul_eq_mul,
    integral_const_mul] at he
  change Real.log b * ν.real D < 2 * ∫ p in D, f p ∂ν
  linarith only [he]

theorem tolerance (d : ℕ) (hd : 8 ≤ d) :
    let ε := Real.sqrt (8/(d:ℝ))
    (0 ≤ ε ∧ ε ≤ 1) ∧
    -4 * Real.log ((15/34:ℝ)^2) ≤ ∑ _a ∈ Finset.range d, ε^2 := by
  intro ε
  have h8 : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hsq : ε^2 = 8/(d:ℝ) := Real.sq_sqrt (by positivity)
  constructor
  · refine ⟨Real.sqrt_nonneg _,?_⟩
    have hb : 8/(d:ℝ) ≤ 1 := (div_le_one hp).mpr h8
    nlinarith
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hsq,mul_div_cancel₀ _ hp.ne']
  have he := Real.exp_one_gt_d9
  have ht := Real.log_le_log (by norm_num : 0 < (34/15:ℝ)) (show (34/15:ℝ) ≤ Real.exp 1 by linarith)
  rw [Real.log_exp] at ht
  rw [Real.log_pow, show (15/34:ℝ) = (34/15:ℝ)⁻¹ by norm_num,Real.log_inv]
  norm_num
  linarith

theorem obstruction_from_error (β : ℝ) (S T : Finset (Link L)) (x : Ω) (A B : Set Ω)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hA : Reads T A) (hB : Reads Tᶜ B)
    (d : ℕ) (hd : 8 ≤ d) :
    let μ := rowLaw β S x
    let ν := μ.prod μ
    let D := (A ∩ B) ×ˢ (Aᶜ ∩ Bᶜ)
    0 < μ.real A → 2 * μ.real A ≤ μ.real Set.univ →
    errorMass μ A B < Real.sqrt (8/(d:ℝ)) * μ.real A →
      0 < ν.real D ∧
      (d:ℝ)/8 * (∫ p in D, Real.exp (-2 * field β T (twin S x p)) ∂ν) < ν.real D ∧
      Real.log ((d:ℝ)/8) * ν.real D < 2 * ∫ p in D, field β T (twin S x p) ∂ν := by
  intro μ ν D hp hh h
  let ε := Real.sqrt (8/(d:ℝ))
  have ht : ε ≤ 1 := (tolerance d hd).1.2
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hl := small_moment β S T x A B ha hb hA hB ht hp hh h
  let I := ∫ p in D, Real.exp (-2 * field β T (twin S x p)) ∂ν
  have hi : 0 ≤ I := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hl' : I < (8/(d:ℝ)) * ν.real D := by
    have he : ε^2 = 8/(d:ℝ) := Real.sq_sqrt (by positivity)
    rw [← he]
    exact lt_of_le_of_lt (le_mul_of_one_le_left hi (by nlinarith : 1 ≤ (2-ε)^2)) hl
  have hm : (d:ℝ)/8 * I < ν.real D := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num : (0:ℝ) < 8)]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hd'] at hl'
    linarith
  exact ⟨lt_of_le_of_lt (mul_nonneg (by positivity) hi) hm, hm,
    log_barrier β S T x D (by positivity) hm⟩

theorem size_barrier (β : ℝ) (S T : Finset (Link L)) (x : Ω) (D : Set (Pair L))
    (b : ℝ) :
    let ν := (rowLaw β S x).prod (rowLaw β S x)
    0 < ν.real D →
    Real.log b * ν.real D < 2 * ∫ p in D, field β T (twin S x p) ∂ν →
    Real.log b < 4 * |β| * (R35.Cut.boundary T).card := by
  intro ν hp h
  apply lt_of_mul_lt_mul_right _ hp.le
  let f := fun p => field β T (twin S x p)
  have hcont : Continuous f :=
    (((continuous_exponent β).sub ((continuous_exponent β).comp (exchange_cont T))).div_const
      (2:ℝ)).comp (twin_cont S x)
  have hle : (∫ p in D, f p ∂ν) ≤ ∫ _p in D, (2 * |β| * (R35.Cut.boundary T).card) ∂ν :=
    integral_mono (cInt _ hcont) (integrable_const _)
      (fun _ => (le_abs_self _).trans (field_cap β T _))
  rw [setIntegral_const,smul_eq_mul] at hle
  change Real.log b * ν.real D < 2 * ∫ p in D, f p ∂ν at h
  linarith only [hle,h]

omit [NeZero L] in
theorem read_pin (S R T : Finset (Link L)) (x : Ω) (U : C(Ω,ℝ)) (σ b : ℝ)
    (hu : Supports R U) (hrt : R ⊆ T) :
    Reads T {z | b < σ * pin S x U z} := by
  intro u v huv
  have he := pin_support S R x U hu u v
    (fun e he => huv e (hrt (Finset.mem_inter.mp he).1))
  simp only [Set.mem_ofPred_eq, he]

variable {n h : ℕ} [NeZero (n*h)]
local notation "Λ" => LatticeConfig 2 (n*h)

/-- A strict failure on the original rims forces a single pair of
adjacent-row threshold events. Every sheet distinguishing these same
two events has a small exponential moment and a large signed mean.
The earlier spatial row is itself a separating sheet. -/
theorem sheet_obstruction (β : ℝ) (hn : 8 ≤ n) (hh : 11 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := fun a => rowPred β S (B \ A) x X a
    let μ := rowLaw β S x
    let ν := μ.prod μ
    let d := h - 3
    let b := (d:ℝ)/8
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < d, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ l r : ℝ,
      let P := {z | l < σ * pin S x (Q a) z}
      let R := {z | r < σ * pin S x (Q (a+1)) z}
      let D := (P ∩ R) ×ˢ (Pᶜ ∩ Rᶜ)
      0 < μ.real P ∧ 2 * μ.real P ≤ μ.real Set.univ ∧
      errorMass μ P R < Real.sqrt (8/(d:ℝ)) * μ.real P ∧
      Reads (spatialRow (cutTime h j a)) P ∧ Reads (spatialRow (cutTime h j (a+1))) R ∧
      Reads (spatialRow (cutTime h j a))ᶜ R ∧
      0 < ν.real D ∧
      ∀ T : Finset (Link (n*h)), Reads T P → Reads Tᶜ R →
        b * (∫ p in D, Real.exp (-2 * field β T (twin S x p)) ∂ν) < ν.real D ∧
        Real.log b * ν.real D < 2 * (∫ p in D, field β T (twin S x p) ∂ν) ∧
        Real.log b < 4 * |β| * (R35.Cut.boundary T).card := by
  intro A B S Q μ ν d b hx hy hq hz hbad
  have hd : 8 ≤ d := by unfold d; omega
  have hh' : 2 ≤ h := by omega
  obtain ⟨a,ha',σ,hs,l,r,hp,hhalf,herr,_⟩ :=
    binary_obstruction β hn hh' i j ha hord x X Y d id monotone_id
      (show d + 2 < h by unfold d; omega) (fun _ => Real.sqrt (8/(d:ℝ)))
      (fun _ _ => (tolerance d hd).1) (tolerance d hd).2 hx hy hq hz hbad
  refine ⟨a,ha',σ,hs,l,r,?_⟩
  let P := {z | l < σ * pin S x (Q a) z}
  let R := {z | r < σ * pin S x (Q (a+1)) z}
  let D := (P ∩ R) ×ˢ (Pᶜ ∩ Rᶜ)
  have mp : MeasurableSet P := measurableSet_lt measurable_const
    (measurable_const.mul (pin S x (Q a)).continuous.measurable)
  have mr : MeasurableSet R := measurableSet_lt measurable_const
    (measurable_const.mul (pin S x (Q (a+1))).continuous.measurable)
  have hu (k : ℕ) (hk : k ≤ d) : Supports (spatialRow (cutTime h j k)) (Q k) :=
    (pred_row β hn hh' i j hord x X k (by unfold d at hk; omega) hx hq hz).1
  have hP := read_pin S _ _ x (Q a) σ l (hu a ha'.le) (Finset.Subset.refl _)
  have hR := read_pin S _ _ x (Q (a+1)) σ r (hu (a+1) ha') (Finset.Subset.refl _)
  have hRc : Reads (spatialRow (cutTime h j a))ᶜ R := by
    apply read_pin S _ _ x (Q (a+1)) σ r (hu (a+1) ha')
    intro e he
    exact Finset.mem_compl.mpr fun h' =>
      (Finset.mem_sdiff.mp (cut_link hn (by omega) i j a ha' e h')).2 he
  have hm (T : Finset (Link (n*h))) (ht : Reads T P) (ht' : Reads Tᶜ R) :=
    obstruction_from_error β S T x P R mp mr ht ht' d hd hp hhalf herr
  have hpos := (hm _ hP hRc).1
  refine ⟨hp,hhalf,herr,hP,hR,hRc,hpos,?_⟩
  intro T ht ht'
  obtain ⟨_,h1,h2⟩ := hm T ht ht'
  exact ⟨h1,h2,size_barrier β S T x D b hpos h2⟩

end Binary
end R35.Twist
