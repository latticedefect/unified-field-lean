import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCWindow
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCMass

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist

variable {n h : ℕ} [NeZero (n*h)]
local notation "Λ" => LatticeConfig 2 (n*h)

/-- For every prescribed schedule and set of prices meeting the threshold,
a violation gives one row with a small move cost for *all* allowed maps. -/
theorem rigid_row (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) (d : ℕ) (K : ℕ → ℕ) (hk : Monotone K) (hd : K d + 2 < h)
    (r : ℕ → ℝ) (hs : -Real.log ((15/34:ℝ)^2) ≤ ∑ a ∈ Finset.range d, r a) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < d, ∃ U : C(Λ,ℝ), Supports (spatialRow (cutTime h j (K a))) U ∧ Quiet B U ∧
      conditionalMean β S U x = 0 ∧ 0 < total β S x (U*U) ∧
      ∀ g : C(Λ,Λ), RowMove S (S \ spatialRow (cutTime h j (K (a+1)))) x g →
        moveCost β S x U g < r a * total β S x (U*U) := by
  intro A B S hx hy hq hz hbad
  let Q := fun a => rowPred β S (B \ A) x X (K a)
  let E := fun a => total β S x (Q a * Q a)
  obtain ⟨hr,hm,hl⟩ := row_obstruction β hn hh i j ha hord x X Y d K hk hd hx hy hq hz hbad
  have hex : ∃ a < d, (E a - E (a+1))/E a < r a := by
    by_contra! hle
    exact hl.not_ge (hs.trans (Finset.sum_le_sum fun a ha => hle a (Finset.mem_range.mp ha)))
  obtain ⟨a,ha',hu⟩ := hex
  obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := hr a ha'.le
  exact ⟨a,ha',Q a,hu₁,hu₂,hu₃,hu₄,fun g hg =>
    (hm a ha' g hg).trans_lt ((div_lt_iff₀ hu₄).mp hu)⟩

theorem row_sign (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (hb : rowBudget β h i j x) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → signedPair β S (15/34) X Y x ≤ 0 := by
  intro A B S hx hy hq hz
  by_contra! hbad
  obtain ⟨d,K,r,hk,hd,hs,hm⟩ := hb
  rcases hs with hs | hs
  · obtain ⟨a,ha',U,hu,hq',hz',hp,hl⟩ :=
      rigid_row β hn hh i j ha hord x X Y d K hk hd r hs hx hy hq hz hbad
    obtain ⟨g,hg,hgain⟩ := hm a ha' U hu hq' hz' hp
    exact (hl g hg).not_ge hgain
  let Q := fun a => rowPred β S (B \ A) x X (K a)
  let E := fun a => total β S x (Q a * Q a)
  obtain ⟨hr,hcost,_⟩ := row_obstruction β hn hh i j ha hord x X Y d K hk hd hx hy hq hz hbad
  have hp (a : ℕ) (hu : a ≤ d) : 0 < E a := (hr a hu).2.2.2
  have hbound (k : ℕ) (hu : k ≤ d) : E k ≤ (∏ a ∈ Finset.range k, (1-r a)) * E 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < d := hu
      obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := hr k hk'.le
      obtain ⟨g,hg,hgain⟩ := hm k hk' (Q k) hu₁ hu₂ hu₃ hu₄
      have hle : r k * E k ≤ E k - E (k+1) := hgain.trans (hcost k hk' g hg)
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

/-- Three intervals with fractional gains of 7/16 suffice. -/
theorem three_rows (β : ℝ) (i j : Fin n) (x : Λ) (K : ℕ → ℕ)
    (hk : Monotone K) (hd : K 3 + 2 < h)
    (hg : ∀ a < 3, RowGain β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) (mask (h:=h) 0 j)
      x (cutTime h j (K a)) (cutTime h j (K (a+1))) (7/16)) :
    rowBudget β h i j x := by
  refine ⟨3,K,fun _ => 7/16,hk,hd,Or.inr ?_,hg⟩
  rw [Finset.prod_const,Finset.card_range]
  norm_num

/-- Keep the original exterior test and its quantifier order. Orient the
conditioning from the earlier-exclusive side in either ordering. -/
def RowCriterion (β : ℝ) (n h : ℕ) [NeZero (n*h)] : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ Apart i j →
    ∃ a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ, ∀ x : LatticeConfig 2 (n*h),
    (∀ d : Fin 3, score (a d) (mid h (rescue i j)) (mid h (rescue j i))
        (axisConfig (view d) x) < level β ^ (n*h*(n*h))) →
    let S := mask (h:=h) 0 i ∪ mask (h:=h) 0 j
    if j.val.succ = i.val ∨ j.val.succ = n + i.val then rowBudget β h i j (onCollar S x)
    else rowBudget β h j i (onCollar S x)

theorem residual_of_rows (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (hr : RowCriterion β n h) :
    Residual β n h := by
  intro i j hij ha
  obtain ⟨a,hgood⟩ := hr i j hij ha
  refine ⟨a,?_⟩
  intro x hg U V hu hv hqu hqv S hzu hzv
  have hb := hgood x hg
  dsimp only at hb
  split at hb
  · next h => exact row_sign β hn hh i j ha h _ hb U V hu hv hqu hzu
  · next hnot =>
      have ho : i.val.succ = j.val ∨ i.val.succ = n + j.val := by
        unfold Apart at ha
        omega
      have ht := row_sign β hn hh j i (fun he => ha he.symm) ho (onCollar S x) hb V U
      dsimp only at ht
      rw [Finset.union_comm (mask (h:=h) 0 j) (mask (h:=h) 0 i)] at ht
      have hw := ht hv hu hqv hzv
      unfold signedPair at hw ⊢
      rw [mul_comm V U,add_comm (conditionalMean _ _ (V*V) _)] at hw
      exact hw

/-- Volume first. The original observable hypotheses remain explicit. -/
theorem row_decay (M n : ℕ → ℕ → ℕ) (H s : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      RowCriterion (β k) (n k v) (H k))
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
  exact residual_of_rows (β k) hq.1 (hh k) hv


section Motion
variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "Haar" => latticeHaar 2 L

/-- Local comparison to the uncorrected square for bounded action increase. -/
theorem move_modulus (β : ℝ) (S : Finset (Link L)) (x : Ω) (U : C(Ω,ℝ))
    (g : C(Ω,Ω)) (b : ℝ) (hb : ∀ u, mass β u ≤ Real.exp b * mass β (g u)) :
    let D := U - U.comp g
    total β S x (D*D) ≤ 2 * (1 + Real.exp b) * moveCost β S x U g := by
  intro D
  let F := (D*D) * mass β
  have h (u : Ω) : F u ≤ (1 + Real.exp b) * moveField β U g u := by
    let w := mass β u
    let v := mass β (g u)
    have hw : 0 < w := Real.exp_pos _
    have hv : 0 < v := Real.exp_pos _
    change D u * D u * w ≤ (1 + Real.exp b) * (w*v*(D u)^2/(w+v))
    rw [← mul_div_assoc,le_div_iff₀ (add_pos hw hv)]
    have hu : w ≤ Real.exp b * v := hb u
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg (D u)) hw.le)]
  have hi (G : C(Ω,ℝ)) : Integrable (fun u => G (splice S x u)) Haar :=
    (pin S x G).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := integral_mono (hi F) ((hi (moveField β U g)).const_mul (1+Real.exp b))
    (fun u => h (splice S x u))
  rw [integral_const_mul] at hs
  change total β S x (D*D) ≤ (1+Real.exp b) * refresh S (moveField β U g) x at hs
  rw [moveCost]
  linarith only [hs]

theorem shear_action (β : ℝ) (hL : 2 ≤ L) (e : Link L) (A : C(Ω,SUN 2))
    (ha : ∀ u, 16*|β| * phase (A u) ≤ 1) (u : Ω) :
    mass β u ≤ Real.exp 1 * mass β (shear e A u) := by
  have hu := edge_log β hL e u (shear e A u) (fun j hj => by
    rcases j with ⟨v,d⟩
    exact (if_neg hj).symm)
  have he : phase (u e.1 e.2 * (shear e A u e.1 e.2)⁻¹) = phase (A u) := by
    rw [show shear e A u e.1 e.2 = A u * u e.1 e.2 from if_pos (show (e.1,e.2) = e from rfl)]
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, phase_inv]
  rw [he, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (ha u)) (Real.exp_pos _).le)

theorem shear_cost (β : ℝ) (hL : 2 ≤ L) (S W : Finset (Link L))
    (x : Ω) (U : C(Ω,ℝ)) (r : ℝ)
    (hsmall : ∀ g : C(Ω,Ω), RowMove S W x g → moveCost β S x U g < r * total β S x (U*U))
    (e : Link L) (he : e ∈ S) (hw : e ∈ W) (A : C(Ω,SUN 2))
    (hc : ∀ u v : Ω, A (splice {e} u v) = A u) (ha : ∀ u, 16*|β| * phase (A u) ≤ 1) :
    let D := U - U.comp ⟨shear e A, shear_cont e A⟩
    total β S x (D*D) < 2 * (1 + Real.exp 1) * r * total β S x (U*U) := by
  intro D
  rw [mul_assoc _ r]
  exact (move_modulus β S x U ⟨shear e A, shear_cont e A⟩ 1
    (shear_action β hL e A ha)).trans_lt (mul_lt_mul_of_pos_left
      (hsmall _ (rowMove_shear S W x e he hw A hc)) (by positivity))
end Motion


theorem cut_link (hn : 8 ≤ n) (hh : 4 ≤ h) (i j : Fin n) (a : ℕ) (ha : a < h-3)
    (e : Link (n*h)) (he : e ∈ spatialRow (cutTime h j a)) :
    e ∈ (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) \ spatialRow (cutTime h j (a+1)) := by
  have ht : e.1 0 = cutTime h j a := (Finset.mem_filter.mp he).2.1
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ((mem_mask 0 j e).mpr
    ⟨h+a, by omega, ht.symm⟩), ?_⟩
  intro hnext
  have hs : cutTime h j (a+1) = cutTime h j a + 1 :=
    Nat.cast_succ (j.val*h+(h+a))
  have hu : cutTime h j a + 1 = cutTime h j a :=
    hs.symm.trans ((Finset.mem_filter.mp hnext).2.1.symm.trans ht)
  have h₁ : (1 : ZMod (n*h)) = 0 := add_left_cancel (hu.trans (add_zero _).symm)
  have hL := ZMod.one_eq_zero_iff.mp h₁
  have hsize := Nat.mul_le_mul hn hh
  omega



def stepPrice (h : ℕ) : ℝ := -Real.log ((15/34:ℝ)^2) / ((h-3 : ℕ):ℝ)

/-- The same row answers every allowed move and every small adaptive shear.
The number of spatial sites and the coupling do not enter the loss fraction. -/
theorem shear_obstruction (β : ℝ) (hn : 8 ≤ n) (hh : 4 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < h-3, ∃ U : C(Λ,ℝ), Supports (spatialRow (cutTime h j a)) U ∧ Quiet B U ∧
      conditionalMean β S U x = 0 ∧ 0 < total β S x (U*U) ∧
      (∀ g : C(Λ,Λ), RowMove S (S \ spatialRow (cutTime h j (a+1))) x g →
        moveCost β S x U g < stepPrice h * total β S x (U*U)) ∧
      ∀ e ∈ spatialRow (cutTime h j a), ∀ M : C(Λ,SUN 2),
        (∀ u v : Λ, M (splice {e} u v) = M u) →
        (∀ u, 16*|β| * phase (M u) ≤ 1) →
        let D := U - U.comp ⟨shear e M, shear_cont e M⟩
        total β S x (D*D) < 2 * (1 + Real.exp 1) * stepPrice h * total β S x (U*U) := by
  intro A B S hx hy hq hz hbad
  have hs : -Real.log ((15/34:ℝ)^2) ≤ ∑ _a ∈ Finset.range (h-3), stepPrice h := by
    have hp : 0 < ((h-3:ℕ):ℝ) := by exact_mod_cast (show 0 < h-3 by omega)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,stepPrice,mul_div_cancel₀ _ hp.ne']
  obtain ⟨a,hk,U,hu,hqu,hzu,hp,hsmall⟩ := rigid_row β hn (by omega) i j ha hord
    x X Y (h-3) (fun k => k) monotone_id (by omega) (fun _ => stepPrice h) hs hx hy hq hz hbad
  refine ⟨a,hk,U,hu,hqu,hzu,hp,hsmall,?_⟩
  intro e he M hc hm
  have hw := cut_link hn hh i j a hk e he
  exact shear_cost β (by have := Nat.mul_le_mul hn hh; omega) S _ x U (stepPrice h) hsmall
    e (Finset.mem_sdiff.mp hw).1 hw M hc hm

end R35.Twist
