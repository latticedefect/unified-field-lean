import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.CKFamily
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BLResidual

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist
namespace Chunk

open scoped Topology

/-- Linear in the number of products, exponentially small in the number
of chunks. No supposition of independence across products. -/
theorem price (β : ℝ) (l k N : ℕ) (hcst : spreadPrice β l ≤ 1/2) :
    1 - (factor β l k)^N ≤ (N:ℝ) * (2 * (1/2 : ℝ)^k) := by
  let p := spreadFloor β l
  let d := (1-p)^k
  have hp : 1/2 ≤ p := by
    unfold p spreadFloor
    linarith only [Real.add_one_le_exp (-(spreadPrice β l)), hcst]
  have hn : 0 ≤ 1-p := sub_nonneg.mpr (prob β l).2
  have hd : 0 ≤ d := pow_nonneg hn _
  have hle : d ≤ (1/2 : ℝ)^k := pow_le_pow_left₀ hn (by linarith only [hp]) _
  have hpd : 0 < p+d := by linarith only [hp,hd]
  have h₁ : 1 - factor β l k ≤ 2 * (1/2 : ℝ)^k := by
    calc
      _ = d / (p+d) := by
        change 1 - p/(p+d) = _
        field_simp
        ring
      _ ≤ 2 * d := by
        rw [div_le_iff₀ hpd]
        linarith only [mul_le_mul_of_nonneg_right hp hd, sq_nonneg d]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by norm_num)
  have hb := one_add_mul_le_pow (show -2 ≤ factor β l k - 1 by
    linarith only [factor_pos β l k]) N
  rw [show 1 + (factor β l k - 1) = factor β l k by ring] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem family_signed {n h : ℕ} [NeZero (n*h)] {ι : Type} [Fintype ι]
    (β : ℝ) (i j : Fin n) (x : LatticeConfig 2 (n*h))
    (z : ι → LatticeSite (n*h)) (m d : ι → ℕ)
    (ht : ∀ r, Hits h j (z r 0)) (hm : ∀ r, 4 ≤ m r) (hl : ∀ r, m r ≤ n*h)
    (hd : ∀ r, 0 < d r) (hd' : ∀ r, d r < n*h)
    (hsep : ∀ r s, s ≠ r → z r 2 ≠ z s 2 ∧ z r 2 ≠ z s 2 + (d s : ZMod (n*h)))
    (f : C(ι → SUN 2, ℝ)) (Y : C(LatticeConfig 2 (n*h), ℝ))
    (hy : Supports (spatialRim 0 (mask (h:=h) 0 j) (mask (h:=h) 0 i)) Y)
    (hz : conditionalMean β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) Y x = 0)
    (l k : ℕ) (hl' : 4 ≤ l) (hk : 0 < k) (hlen : ∀ r, k*l ≤ m r)
    (hcst : spreadPrice β l ≤ 1/2) (c : ℝ) (hc : 0 < c)
    (hb : (Fintype.card ι : ℝ) * (2 * (1/2 : ℝ)^k) ≤ c^2) :
    signedPair β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) c
      (f.comp (pack (fun r => rectRoute (z r) (m r) (d r)))) Y x ≤ 0 := by
  have hs (r) : runLinks (z r) 0 (m r) ⊆ mask (h:=h) 0 j := by
    intro e he
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    rw [mem_mask]
    change Hits h j (pt (z r) 0 a 0)
    simp only [pt, Pi.add_apply, Pi.single_eq_same, Nat.cast_zero,
      Pi.single_eq_of_ne (by decide : (0:Fin 4) ≠ 1), add_zero]
    exact ht r
  refine joint_signed β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) x _
    (rect_valid _ z m d hm hl hd hd' (fun r e he => Finset.mem_union_right _ (hs r he)) hsep)
    l k hl' hk hlen f Y ?_ hz c hc ?_
  · intro r u v huv
    refine hy u v fun e he => huv e ?_
    intro hw
    exact Finset.mem_compl.mp (rim_out _ _ (Finset.mem_inter.mp
      (Finset.mem_filter.mp he).1).1) (hs r hw)
  · exact (price β l k _ hcst).trans hb

theorem physical_family (β : ℕ → ℝ) (h K l b : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ l k ∧ 0 < b k ∧ b k * l k ≤ h k ∧ spreadPrice (β k) (l k) ≤ 1/2)
    (hr : Tendsto (fun k => (K k:ℝ) * (1/2 : ℝ)^(b k)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (ι : Type) [Fintype ι]
      (z : ι → LatticeSite (n*h k)) (m d : ι → ℕ),
      Fintype.card ι ≤ K k → (∀ r, Hits (h k) j (z r 0)) →
      (∀ r, h k ≤ m r) → (∀ r, m r ≤ n*h k) →
      (∀ r, 0 < d r) → (∀ r, d r < n*h k) →
      (∀ r s, s ≠ r → z r 2 ≠ z s 2 ∧ z r 2 ≠ z s 2 + (d s : ZMod (n*h k))) →
      ∀ (f : C(ι → SUN 2, ℝ)) (Y : C(LatticeConfig 2 (n*h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      Supports (spatialRim 0 B A) Y → conditionalMean (β k) (A ∪ B) Y x = 0 →
      signedPair (β k) (A ∪ B) c
        (f.comp (pack (fun r => rectRoute (z r) (m r) (d r)))) Y x ≤ 0 := by
  have hp : Tendsto (fun k => (K k:ℝ) * (2 * (1/2 : ℝ)^(b k))) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_left_comm (2:ℝ)] using hr.const_mul 2
  filter_upwards [hh, hp.eventually (gt_mem_nhds (by positivity : (0:ℝ) < c^2))] with k hk hb
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hk
  intro n _ i j x ι _ z m d hK ht hm hl hd hd' hsep f Y A B hy hz
  have hsize : 4 ≤ h k := h₁.trans ((Nat.le_mul_of_pos_left _ h₂).trans h₃)
  refine family_signed (β k) i j x z m d ht (fun r => hsize.trans (hm r)) hl hd hd' hsep
    f Y hy hz (l k) (b k) h₁ h₂ (fun r => h₃.trans (hm r)) h₄ c hc ?_
  exact (mul_le_mul_of_nonneg_right (show (Fintype.card ι:ℝ) ≤ K k by exact_mod_cast hK)
    (by positivity)).trans hb.le

/-- A violating pair stays separated in conditional mean square from
every continuous joint function of an admissible rectangle family. -/
theorem family_exclusion (β : ℕ → ℝ) (h K l b : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ l k ∧ 0 < b k ∧ b k * l k ≤ h k ∧ spreadPrice (β k) (l k) ≤ 1/2)
    (hr : Tendsto (fun k => (K k:ℝ) * (1/2 : ℝ)^(b k)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n) (x : LatticeConfig 2 (n*h k))
      (X Y : C(LatticeConfig 2 (n*h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let E := fun F => conditionalMean (β k) (A ∪ B) F x
      Supports (spatialRim 0 B A) Y → E Y = 0 →
      15/34 * (E (X*X) + E (Y*Y)) < 2 * E (X*Y) →
      ∀ (ι : Type) [Fintype ι] (z : ι → LatticeSite (n*h k)) (m d : ι → ℕ),
      Fintype.card ι ≤ K k → (∀ r, Hits (h k) j (z r 0)) →
      (∀ r, h k ≤ m r) → (∀ r, m r ≤ n*h k) →
      (∀ r, 0 < d r) → (∀ r, d r < n*h k) →
      (∀ r s, s ≠ r → z r 2 ≠ z s 2 ∧ z r 2 ≠ z s 2 + (d s : ZMod (n*h k))) →
      ∀ f : C(ι → SUN 2, ℝ),
      let W := f.comp (pack (fun r => rectRoute (z r) (m r) (d r)))
      E (X*X) < 6 * E ((X-W)*(X-W)) := by
  filter_upwards [physical_family β h K l b hh hr (1/100) (by norm_num)] with k hk
  intro n _ i j x X Y A B E hy hz hbad ι _ z m d hK ht hm hl hd hd' hsep f W
  have hw := hk n i j x ι z m d hK ht hm hl hd hd' hsep f Y hy hz
  have ha : total (β k) (A ∪ B) x (X*X) <
      6 * total (β k) (A ∪ B) x ((X-W)*(X-W)) :=
    lt_of_not_ge fun he => (sub_pos.mpr hbad).not_ge (sign_stable (β k) x (A ∪ B) X Y W hw he)
  rw [total_eq, total_eq, ← mul_assoc] at ha
  exact lt_of_mul_lt_mul_right ha (pinned_mass_pos _ _ _).le

section Row

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

theorem residual_cost (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (U V W : C(Ω,ℝ)) (p δ : ℝ) (hp : 0 < p)
    (hc : total β S x (U*V) = total β S x (V*V))
    (hl : total β S x (U*U) - total β S x (V*V) < δ * total β S x (U*U))
    (hw : p * total β S x (V*V) ≤
      total β S x (((1/2:ℝ) • W - V)*((1/2:ℝ) • W - V))) :
    (2*p*(1-δ)-1) * total β S x (U*U) < total β S x ((U-W)*(U-W)) := by
  have hx (F G : C(Ω,ℝ)) :
      total β S x ((F-G)*(F-G)) =
        total β S x (F*F) + total β S x (G*G) - 2*total β S x (F*G) := by
    simpa only [one_smul, one_pow, one_mul, mul_one] using square_total β S x F G 1
  have hh := total_nonneg β S x (((1/2:ℝ) • W - (U-V))*((1/2:ℝ) • W - (U-V)))
    fun _ => mul_self_nonneg _
  rw [square_total, hx, hc, mul_sub W U V, map_sub, mul_comm W U] at hh
  rw [square_total] at hw
  rw [hx]
  linarith only [hw,hh,mul_lt_mul_of_pos_left hl hp]

theorem triangle (β : ℝ) (S : Finset (Link L)) (x : Ω) (U V Z : C(Ω,ℝ)) :
    total β S x ((U-Z)*(U-Z)) ≤
      2 * total β S x ((U-V)*(U-V)) + 2 * total β S x ((Z-V)*(Z-V)) := by
  have he : (U-Z)*(U-Z) + (U-V+(Z-V))*(U-V+(Z-V)) =
      (2:ℝ) • ((U-V)*(U-V)) + (2:ℝ) • ((Z-V)*(Z-V)) := by
    ext u
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring
  have ha := congrArg (total β S x) he
  rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ha
  exact (le_add_of_nonneg_right (total_nonneg β S x
    ((U-V+(Z-V))*(U-V+(Z-V))) (fun _ => mul_self_nonneg _))).trans_eq ha

/-- A good approximation to a slow predictor remains useful after
averaging out the path variables, at explicit cost in the row loss. -/
theorem erase_cost (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (U V W Z : C(Ω,ℝ)) (p δ : ℝ) (hp : 0 < p)
    (hc : total β S x (U*V) = total β S x (V*V))
    (hl : total β S x (U*U) - total β S x (V*V) < δ * total β S x (U*U))
    (hw : p * total β S x ((Z-V)*(Z-V)) ≤ total β S x ((W-V)*(W-V))) :
    p * total β S x ((U-Z)*(U-Z)) <
      4 * total β S x ((U-W)*(U-W)) + (2*p+4)*δ*total β S x (U*U) := by
  have hd := square_total β S x U V 1
  rw [one_smul,one_pow,one_mul,mul_one,hc] at hd
  have hm : total β S x ((U-V)*(U-V)) < δ * total β S x (U*U) := by
    linarith only [hd,hl]
  have ht := triangle β S x W U V
  rw [show (W-U)*(W-U) = (U-W)*(U-W) by ring,
      show (V-U)*(V-U) = (U-V)*(U-V) by ring] at ht
  linarith only [hw, ht, hm, mul_lt_mul_of_pos_left hm hp,
    mul_le_mul_of_nonneg_left (triangle β S x U V Z) hp.le]

end Row

variable {n h : ℕ} [NeZero (n*h)]
local notation "Λ" => LatticeConfig 2 (n*h)

/-- One witness works for all probes. Erasing a whole family of long
products does not require the observable to have zero Haar average. -/
theorem retention (β : ℝ) (hn : 8 ≤ n) (hh : 4 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := fun a => rowPred β S (B \ A) x X a
    let E := fun a => total β S x (Q a * Q a)
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < h-3, Supports (spatialRow (cutTime h j a)) (Q a) ∧ Quiet B (Q a) ∧
      conditionalMean β S (Q a) x = 0 ∧ 0 < E a ∧
      ∀ (ι : Type) [Fintype ι] (b : ι → Route (n*h)), Valid S b →
      (∀ r, (b r).links ⊆ spatialRow (cutTime h j a)) →
      ∀ l k : ℕ, 4 ≤ l → 0 < k → (∀ r, k*l ≤ (b r).m) →
      ∀ f : C(Λ × (ι → SUN 2), ℝ),
      (∀ r v, Avoids (b r).links (fun u => f (u,v))) →
      ∀ Z : C(Λ,ℝ), (∀ u, (∫ v, f (u,v) ∂(rotations ι)) = Z u) →
      let W := rotated (pack b) f 1
      let p := (factor β l k)^(Fintype.card ι)
      p * total β S x ((Q a-Z)*(Q a-Z)) <
        4 * total β S x ((Q a-W)*(Q a-W)) + (2*p+4)*stepPrice h*E a ∧
      (Z = 0 → (2*p*(1-stepPrice h)-1) * E a < total β S x ((Q a-W)*(Q a-W))) := by
  intro A B S Q E hx hy hq hz hbad
  have hs : -Real.log ((15/34:ℝ)^2) ≤ ∑ _a ∈ Finset.range (h-3), stepPrice h := by
    have hp : 0 < ((h-3:ℕ):ℝ) := by exact_mod_cast (show 0 < h-3 by omega)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,stepPrice,mul_div_cancel₀ _ hp.ne']
  obtain ⟨hr,_,hloss⟩ := row_obstruction β hn (by omega) i j ha hord x X Y
    (h-3) id monotone_id (by simp only [id_eq]; omega) hx hy hq hz hbad
  have hex : ∃ a < h-3, (E a - E (a+1))/E a < stepPrice h := by
    by_contra! hle
    exact hloss.not_ge (hs.trans (Finset.sum_le_sum fun a he => hle a (Finset.mem_range.mp he)))
  obtain ⟨a,ha',hu⟩ := hex
  obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := hr a ha'.le
  refine ⟨a,ha',hu₁,hu₂,hu₃,hu₄,?_⟩
  intro ι _ b hb hrow l k hl hk hm f hf Z hz' W p
  let V := Q (a+1)
  have hv (r : ι) : Avoids (b r).links V := by
    intro u v huv
    apply (hr (a+1) ha').1 u v
    intro e he
    exact huv e fun h' => (Finset.mem_sdiff.mp
      (cut_link hn hh i j a ha' e (hrow r h'))).2 he
  have hp : 0 < p := pow_pos (factor_pos β l k) _
  constructor
  · have hw := joint_square β S x (pack b) f V p 1 hp.le Z hz'
      (joint_rotate β S x b hb l k hl hk hm f hf V hv 1)
    simp only [one_smul] at hw
    exact erase_cost β S x (Q a) V W Z p (stepPrice h) hp
      (row_cov β S (B \ A) x X (Nat.le_succ a)) ((div_lt_iff₀ hu₄).mp hu) hw
  rintro rfl
  have hw := joint_square β S x (pack b) f V p (1/2) hp.le 0 hz'
    (joint_rotate β S x b hb l k hl hk hm f hf V hv (1/2))
  simp only [smul_zero, zero_sub, neg_mul_neg] at hw
  exact residual_cost β S x (Q a) V W p (stepPrice h) hp
    (row_cov β S (B \ A) x X (Nat.le_succ a)) ((div_lt_iff₀ hu₄).mp hu) hw

/-- A single actual row predictor resists every such test, even with
arbitrary dependence on off-run links. The zero-Haar-average hypothesis
is conditional on all the other links, not centering in the Wilson law. -/
theorem obstruction (β : ℝ) (hn : 8 ≤ n) (hh : 4 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := fun a => rowPred β S (B \ A) x X a
    let E := fun a => total β S x (Q a * Q a)
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < h-3, Supports (spatialRow (cutTime h j a)) (Q a) ∧ Quiet B (Q a) ∧
      conditionalMean β S (Q a) x = 0 ∧ 0 < E a ∧
      ∀ (ι : Type) [Fintype ι] (b : ι → Route (n*h)), Valid S b →
      (∀ r, (b r).links ⊆ spatialRow (cutTime h j a)) →
      ∀ l k : ℕ, 4 ≤ l → 0 < k → (∀ r, k*l ≤ (b r).m) →
      ∀ f : C(Λ × (ι → SUN 2), ℝ),
      (∀ r v, Avoids (b r).links (fun u => f (u,v))) →
      (∀ u, (∫ v, f (u,v) ∂(rotations ι)) = 0) →
      let W := rotated (pack b) f 1
      (2*(factor β l k)^(Fintype.card ι)*(1-stepPrice h)-1) * E a <
        total β S x ((Q a-W)*(Q a-W)) := by
  intro A B S Q E hx hy hq hz hbad
  obtain ⟨a,ha',hu,hqu,hzu,he,hs⟩ :=
    retention β hn hh i j ha hord x X Y hx hy hq hz hbad
  refine ⟨a,ha',hu,hqu,hzu,he,?_⟩
  intro ι _ b hb hrow l k hl hk hm f hf hz'
  exact (hs ι b hb hrow l k hl hk hm f hf 0 hz').2 rfl

/-- If a probe is built from the chosen products plus a set C of
supplementary links, a witness on the very same C suffices after averaging.
C can in particular be restricted to a subset of the earlier row. -/
theorem restricted_support (β : ℝ) (hn : 8 ≤ n) (hh : 4 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := fun a => rowPred β S (B \ A) x X a
    let E := fun a => total β S x (Q a * Q a)
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < h-3, Supports (spatialRow (cutTime h j a)) (Q a) ∧ Quiet B (Q a) ∧
      conditionalMean β S (Q a) x = 0 ∧ 0 < E a ∧
      ∀ (ι : Type) [Fintype ι] (b : ι → Route (n*h)), Valid S b →
      (∀ r, (b r).links ⊆ spatialRow (cutTime h j a)) →
      ∀ l k : ℕ, 4 ≤ l → 0 < k → (∀ r, k*l ≤ (b r).m) →
      ∀ C₀ : Finset (Link (n*h)), (∀ r, Disjoint C₀ (b r).links) →
      ∀ f : C(Λ × (ι → SUN 2), ℝ), (∀ v, Supports C₀ (fun u => f (u,v))) →
      let W := rotated (pack b) f 1
      let p := (factor β l k)^(Fintype.card ι)
      ∃ Z : C(Λ,ℝ), Supports C₀ Z ∧
        (∀ u, (∫ v, f (u,v) ∂(rotations ι)) = Z u) ∧
        p * total β S x ((Q a-Z)*(Q a-Z)) <
          4 * total β S x ((Q a-W)*(Q a-W)) + (2*p+4)*stepPrice h*E a := by
  classical
  intro A B S Q E hx hy hq hz hbad
  obtain ⟨a,ha',hu,hqu,hzu,he,hs⟩ :=
    retention β hn hh i j ha hord x X Y hx hy hq hz hbad
  refine ⟨a,ha',hu,hqu,hzu,he,?_⟩
  intro ι _ b hb hrow l k hl hk hm C₀ hc f hf W p
  have hf' (r : ι) (v : ι → SUN 2) : Avoids (b r).links (fun u => f (u,v)) := by
    intro u w huw
    exact hf v u w fun e he' => huw e (Finset.disjoint_left.mp (hc r) he')
  let μ := Measure.pi fun _ : ι => sunHaar 2
  let Z : C(Λ,ℝ) := ⟨fun u => ∫ v, f (u,v) ∂μ, by
    have ht : Continuous (Function.uncurry (fun (u : Λ) (v : ι → SUN 2) => f (u,v))) :=
      f.continuous
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ) ht isCompact_univ)⟩
  have hz' (u : Λ) : (∫ v, f (u,v) ∂(rotations ι)) = Z u := rfl
  refine ⟨Z,?_,hz',(hs ι b hb hrow l k hl hk hm f hf' Z hz').1⟩
  intro u w huw
  exact integral_congr_ae (μ:=μ) (ae_of_all _ fun v => hf v u w huw)

end Chunk
end R35.Twist
