import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCPath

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



theorem log_loss (E : ℕ → ℝ) (d : ℕ) (hp : ∀ i ≤ d, 0 < E i)
    (hb : (15/34:ℝ)^2 * E 0 < E d) :
    ∑ i ∈ Finset.range d, ((E i - E (i+1))/E i) < -Real.log ((15/34:ℝ)^2) := by
  let f := fun i => -Real.log (E i)
  have hstep (i : ℕ) (hi : i ∈ Finset.range d) :
      (E i - E (i+1))/E i ≤ f (i+1) - f i := by
    have hil := Finset.mem_range.mp hi
    have h₀ := hp i hil.le
    have h₁ := hp (i+1) hil
    have ht := Real.log_le_sub_one_of_pos (div_pos h₁ h₀)
    rw [Real.log_div h₁.ne' h₀.ne'] at ht
    rw [sub_div, div_self h₀.ne']
    unfold f
    linarith only [ht]
  refine lt_of_le_of_lt (Finset.sum_le_sum hstep) ?_
  rw [Finset.sum_range_sub]
  have hc : 0 < (15/34:ℝ)^2 := by norm_num
  have he := hp 0 (Nat.zero_le d)
  have ht := Real.log_lt_log (mul_pos hc he) hb
  rw [Real.log_mul hc.ne' he.ne'] at ht
  unfold f
  linarith only [ht]


def RowMove (S W : Finset (Link L)) (x : Ω) (g : C(Ω,Ω)) : Prop :=
  (∀ u, ∀ e ∈ Wᶜ, g u e.1 e.2 = u e.1 e.2) ∧
    ∀ F : C(Ω,ℝ), refresh S (F.comp g) x = refresh S F x

theorem RowMove.id (S W : Finset (Link L)) (x : Ω) :
    RowMove S W x (ContinuousMap.id Ω) :=
  ⟨fun _ _ _ => rfl, fun _ => rfl⟩

theorem RowMove.comp {S W : Finset (Link L)} {x : Ω} {g h : C(Ω,Ω)}
    (hg : RowMove S W x g) (hh : RowMove S W x h) : RowMove S W x (g.comp h) := by
  constructor
  · exact fun u e he => (hg.1 (h u) e he).trans (hh.1 u e he)
  · exact fun F => (hh.2 (F.comp g)).trans (hg.2 F)

theorem rowMove_shear (S W : Finset (Link L)) (x : Ω) (e : Link L)
    (he : e ∈ S) (hw : e ∈ W) (A : C(Ω,SUN 2))
    (ha : ∀ u v : Ω, A (splice {e} u v) = A u) :
    RowMove S W x ⟨shear e A, shear_cont e A⟩ := by
  constructor
  · rintro u ⟨v,d⟩ hf
    have hn : (v,d) ≠ e := fun h => Finset.mem_compl.mp hf (h.symm ▸ hw)
    change shear e A u v d = u v d
    rw [shear, if_neg hn]
  · exact fun F => shear_refresh S x e he A ha F
      (F.comp ⟨shear e A, shear_cont e A⟩) (fun _ => rfl)

theorem RowMove.foldr {S W : Finset (Link L)} {x : Ω} (gs : List (C(Ω,Ω)))
    (hg : ∀ g ∈ gs, RowMove S W x g) :
    RowMove S W x (gs.foldr (fun g h => g.comp h) (ContinuousMap.id Ω)) := by
  induction gs with
  | nil => exact RowMove.id S W x
  | cons g gs ih =>
    exact (hg g List.mem_cons_self).comp (ih fun h hh => hg h (List.mem_cons_of_mem _ hh))

/-- Weighted square separating two actual Wilson fields. -/
def moveField (β : ℝ) (U : C(Ω,ℝ)) (g : C(Ω,Ω)) : C(Ω,ℝ) :=
  let w := mass β
  let v := w.comp g
  let d := U - U.comp g
  ⟨fun u => (w u * v u * (d u)^2) / (w u + v u),
    ((w.continuous.mul v.continuous).mul (d.continuous.pow 2)).div
      (w.continuous.add v.continuous) (fun _ =>
        (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')⟩

def moveCost (β : ℝ) (S : Finset (Link L)) (x : Ω) (U : C(Ω,ℝ)) (g : C(Ω,Ω)) : ℝ :=
  refresh S (moveField β U g) x / 2

theorem paired_square (a b u v y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*b*(u-v)^2/(a+b) + (a*(u-y) + b*(v-y))^2/(a+b) =
      (u-y)*(u-y)*a + (v-y)*(v-y)*b := by
  rw [← add_div,div_eq_iff (add_pos ha hb).ne']
  ring

/-- The move may alter any links in W and may depend on the field.
No Wilson invariance under the move is assumed. -/
theorem move_le (β : ℝ) (S W : Finset (Link L)) (x : Ω) (U V : C(Ω,ℝ))
    (g : C(Ω,Ω)) (hg : RowMove S W x g) (hv : ∀ u, V (g u) = V u) :
    moveCost β S x U g ≤ total β S x ((U-V)*(U-V)) := by
  let F := (U-V)*(U-V)*mass β
  have h (u : Ω) : moveField β U g u ≤ (F + F.comp g) u := by
    change mass β u * mass β (g u) * (U u - U (g u))^2 / (mass β u + mass β (g u)) ≤
      (U u - V u)*(U u - V u)*mass β u + (U (g u) - V (g u))*(U (g u) - V (g u))*mass β (g u)
    rw [hv]
    have ha : 0 < mass β u := Real.exp_pos _
    have hb : 0 < mass β (g u) := Real.exp_pos _
    rw [← paired_square _ _ _ _ _ ha hb]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (add_pos ha hb).le)
  have hi (G : C(Ω,ℝ)) : Integrable (fun u => G (splice S x u)) H :=
    (pin S x G).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : refresh S (moveField β U g) x ≤ refresh S F x + refresh S (F.comp g) x := by
    change (∫ u, moveField β U g (splice S x u) ∂H) ≤
      (∫ u, F (splice S x u) ∂H) + ∫ u, F.comp g (splice S x u) ∂H
    rw [← integral_add (hi F) (hi (F.comp g))]
    exact integral_mono (hi _) (hi (F + F.comp g)) fun u => h _
  rw [hg.2 F] at hle
  change refresh S (moveField β U g) x / 2 ≤ refresh S F x
  linarith only [hle]


theorem move_le_cov (β : ℝ) (S W : Finset (Link L)) (x : Ω) (U V : C(Ω,ℝ))
    (g : C(Ω,Ω)) (hg : RowMove S (S \ W) x g) (hv : Supports W V)
    (hc : total β S x (U*V) = total β S x (V*V)) :
    moveCost β S x U g ≤ total β S x (U*U) - total β S x (V*V) := by
  have hV (u : Ω) : V (g u) = V u :=
    hv _ _ fun e he => hg.1 u e (Finset.mem_compl.mpr (fun h => (Finset.mem_sdiff.mp h).2 he))
  have he : (U - V)*(U - V) = U*U - V*V - (U*V - V*V) - (U*V - V*V) := by ring
  have ht := move_le β S _ x U V g hg hV
  rw [he,map_sub,map_sub,map_sub,map_sub,hc,sub_self,sub_zero,sub_zero] at ht
  exact ht

/-- No dependence on a second observable is allowed in this hypothesis. -/
def RowGain (β : ℝ) (S B : Finset (Link L)) (x : Ω) (t s : ZMod L) (r : ℝ) : Prop :=
  ∀ U : C(Ω,ℝ), Supports (spatialRow t) U → Quiet B U →
    conditionalMean β S U x = 0 → 0 < total β S x (U*U) →
    ∃ g : C(Ω,Ω), RowMove S (S \ spatialRow s) x g ∧
      r * total β S x (U*U) ≤ moveCost β S x U g

theorem zero_gain (β : ℝ) (S B : Finset (Link L)) (x : Ω) (t s : ZMod L) :
    RowGain β S B x t s 0 := by
  intro U _ _ _ _
  refine ⟨ContinuousMap.id Ω,RowMove.id _ _ _,?_⟩
  have he : moveField β U (ContinuousMap.id Ω) = 0 := by
    ext u
    change _ * (U u - U u)^2 / _ = (0:ℝ)
    simp
  rw [moveCost,he,zero_mul]
  exact div_nonneg (integral_nonneg (fun _ => le_refl _)) (by norm_num)

variable {n h : ℕ} [NeZero (n*h)]
local notation "Λ" => LatticeConfig 2 (n*h)

/-- The schedule and all lower bounds may depend on the pin.
The choice of the move may additionally depend on the single row test. -/
def rowBudget (β : ℝ) (h : ℕ) {n : ℕ} [NeZero (n*h)] (i j : Fin n)
    (x : LatticeConfig 2 (n*h)) : Prop :=
  let A := mask (h:=h) 0 i
  let B := mask (h:=h) 0 j
  ∃ (d : ℕ) (K : ℕ → ℕ) (r : ℕ → ℝ), Monotone K ∧ K d + 2 < h ∧
    (-Real.log ((15/34:ℝ)^2) ≤ ∑ a ∈ Finset.range d, r a ∨
      (∏ a ∈ Finset.range d, (1-r a)) ≤ (15/34:ℝ)^2) ∧
    ∀ a < d, RowGain β (A ∪ B) B x (cutTime h j (K a)) (cutTime h j (K (a+1))) (r a)

theorem row_obstruction (β : ℝ) (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) (d : ℕ) (K : ℕ → ℕ) (hk : Monotone K) (hd : K d + 2 < h) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := fun a => rowPred β S (B \ A) x X (K a)
    let E := fun a => total β S x (Q a * Q a)
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    (∀ a ≤ d, Supports (spatialRow (cutTime h j (K a))) (Q a) ∧ Quiet B (Q a) ∧
      conditionalMean β S (Q a) x = 0 ∧ 0 < E a) ∧
    (∀ a < d, ∀ g : C(Λ,Λ), RowMove S (S \ spatialRow (cutTime h j (K (a+1)))) x g →
      moveCost β S x (Q a) g ≤ E a - E (a+1)) ∧
    ∑ a ∈ Finset.range d, ((E a - E (a+1))/E a) < -Real.log ((15/34:ℝ)^2) := by
  intro A B S Q E hx hy hq hz hbad
  have hk' (a : ℕ) (hu : a ≤ d) : K a + 2 < h := by
    have := hk hu
    omega
  have hf (a : ℕ) (hu : a ≤ d) : (15/34:ℝ)^2 * total β S x (X*X) < E a :=
    row_floor β hn hh i j ha x X Y (K a) (by have := hk' a hu; omega) hy hbad
  have hp (a : ℕ) (hu : a ≤ d) : 0 < E a :=
    lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (total_nonneg β S x (X*X)
      (fun _ => mul_self_nonneg _))) (hf a hu)
  have hr (a : ℕ) (hu : a ≤ d) :=
    pred_row β hn hh i j hord x X (K a) (hk' a hu) hx hq hz
  refine ⟨fun a hu => ⟨(hr a hu).1,(hr a hu).2.1,(hr a hu).2.2,hp a hu⟩,?_,?_⟩
  · intro a hu g hg
    exact move_le_cov β S _ x (Q a) (Q (a+1)) g hg (hr (a+1) hu).1
      (row_cov β S (B \ A) x X (hk (Nat.le_succ a)))
  exact log_loss E d hp (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (row_ceiling β S (B \ A) x X (K 0)) (sq_nonneg _)) (hf d le_rfl))

end R35.Twist
