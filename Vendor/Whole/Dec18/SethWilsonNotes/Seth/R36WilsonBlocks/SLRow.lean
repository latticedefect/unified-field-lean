import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SLMarks

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist
namespace Short
open YMCentre.Compactified (halfReTr)

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

/-- No separation assumption. Include the diagonal even for relations
that need not be reflexive. -/
theorem sparse_bound (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (s : Finset (Link L)) (R : s → C(Ω,ℝ))
    (ho : ∀ e b : s, e ≠ b → ¬ coface e.val b.val → total β S x (R e * R b) = 0) :
    let W := ∑ e, R e
    total β S x (W*W) ≤ 65 * ∑ e, total β S x (R e * R e) := by
  classical
  intro W
  let E := fun e => total β S x (R e * R e)
  have hn (e) : 0 ≤ E e := total_nonneg β S x (R e*R e) fun _ => mul_self_nonneg _
  let B := fun e b : s => if coface e.val b.val then E e else (0:ℝ)
  have hb (e : s) : ∑ b, B e b ≤ 64 * E e := by
    unfold B
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast coface_count s e) (hn e)
  have pair (e b : s) : 2 * total β S x (R e * R b) ≤
      (if e = b then 2 * E e else 0) + B e b + B b e := by
    by_cases he : e = b
    · subst b
      have h : 0 ≤ B e e := by unfold B; split; exact hn e; exact le_rfl
      rw [if_pos rfl]
      change 2 * E e ≤ _
      linarith only [h]
    rw [if_neg he,zero_add]
    by_cases hc : coface e.val b.val
    · simp only [B,if_pos hc,if_pos (coface_symm hc)]
      have h := total_nonneg β S x ((R e-R b)*(R e-R b)) fun _ => mul_self_nonneg _
      rw [show (R e-R b)*(R e-R b) = (R e*R e)+(R b*R b) -
          (R e*R b + R e*R b) by ring, map_sub, map_add, map_add] at h
      unfold E
      linarith only [h]
    · have hf : ¬ coface b.val e.val := fun h => hc (coface_symm h)
      simp only [B,if_neg hc,if_neg hf,ho e b he hc,mul_zero,add_zero,le_refl]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun e _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun b _ => pair e b)
  have hbud := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => hb e)
  rw [← Finset.mul_sum] at hbud
  have hswap : (∑ e, ∑ b, B b e) = ∑ e, ∑ b, B e b := Finset.sum_comm
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum] at hsum
  rw [hswap] at hsum
  have heq : total β S x (W*W) = ∑ e, ∑ b, total β S x (R e * R b) := by
    unfold W
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, map_sum]
  rw [heq]
  change _ ≤ 65 * ∑ e, E e
  linarith only [hsum,hbud]

theorem project_off (β : ℝ) (S : Finset (Link L)) (x : Ω) (e : Link L) (he : e ∈ S)
    (F G : C(Ω,ℝ)) (hg : Supports ({e} : Finset (Link L))ᶜ G) :
    total β S x ((F-conditionalMean β {e} F)*G) = 0 := by
  rw [sub_mul, map_sub, sub_eq_zero]
  exact FrontBase.sub_cross β S {e} x (Finset.singleton_subset_iff.mpr he) F G hg

/-- The local part F e can include contributions that overlap and depend
on other marked links on a common plaquette. The same W is used at all e. -/
theorem local_sum (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (s : Finset (Link L)) (hs : s ⊆ S)
    (W : C(Ω,ℝ)) (F : s → C(Ω,ℝ)) (hf : ∀ e : s, LinearAt e.val (F e))
    (hw : ∀ e : s, Supports ({e.val} : Finset (Link L))ᶜ (W-F e : C(Ω,ℝ)))
    (ho : ∀ e b : s, e ≠ b → ¬ coface e.val b.val →
      Supports ({b.val} : Finset (Link L))ᶜ (F e)) :
    ∑ e, total β S x (F e * F e) ≤ cost β * (65 * total β S x (W*W)) := by
  let P := fun e : s => conditionalMean β {e.val} (F e)
  let R := fun e => F e - P e
  let J := ∑ e, R e
  let E := ∑ e, total β S x (R e * R e)
  have he (e : s) : total β S x (R e * W) = total β S x (R e * R e) := by
    have hp : Supports ({e.val} : Finset (Link L))ᶜ (W-R e : C(Ω,ℝ)) := by
      rw [show W-R e = W-F e+P e by unfold R; abel]
      intro u v huv
      exact congrArg₂ (· + ·) (hw e u v huv) (mean_outside β _ (F e) u v huv)
    have h := project_off β S x e.val (hs e.property) (F e) (W-R e) hp
    rw [mul_sub, map_sub, sub_eq_zero] at h
    exact h
  have hr (e b : s) (heb : e ≠ b) (hco : ¬ coface e.val b.val) :
      total β S x (R e * R b) = 0 := by
    apply project_off β S x e.val (hs e.property) (F e)
    have hn : ¬ coface b.val e.val := fun h => hco (coface_symm h)
    have ha := ho b e heb.symm hn
    intro u v huv
    exact congrArg₂ (· - ·) (ha u v huv) (preserve β _ _ hn (F b) ha u v huv)
  have hsum : total β S x (J*W) = E := by
    unfold J E
    rw [Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun e _ => he e
  have ht : total β S x (J*J) ≤ 65 * E := sparse_bound β S x s R hr
  have hd : E ≤ 65 * total β S x (W*W) := by
    have h := total_nonneg β S x (((65:ℝ) • W - J)*((65:ℝ) • W - J))
      fun _ => mul_self_nonneg _
    rw [square_total, mul_comm W J, hsum] at h
    linarith only [h,ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (cost_pos β).le)
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ =>
    single β hL S x e.val (hs e.property) (F e) (P e) (hf e) (mean_outside β _ _)

/- Adapt the four oriented incidence cases from DRFace.mix_face, now
with a specified link and a direct incidence witness. -/
private theorem mix_incident {p a : ℝ} {s : Finset (Link L)} (hL : 2 ≤ L)
    (hd : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → ¬ coface e f)
    {U V W : Ω}
    (hm : ∀ e ∈ s, Mix p a (U e.1 e.2) (V e.1 e.2) (W e.1 e.2))
    (hf : ∀ e : Link L, e ∉ s → U e.1 e.2 = W e.1 e.2 ∧ V e.1 e.2 = W e.1 e.2)
    (q : FaceId L) (hq' : q ∈ faces L)
    (e : Link L) (he : e ∈ s) (hp : e ∈ plaqLinks q.1 q.2.1 q.2.2) :
    Mix p a (hol U q) (hol V q) (hol W q) := by
  obtain ⟨x,i,j⟩ := q
  have hij : i < j := (faces_mem _).mp hq'
  have fixed (y : LatticeSite L) (d : Fin 4) (hy : (y,d) ∈ plaqLinks x i j)
      (hne : (y,d) ≠ e) : U y d = W y d ∧ V y d = W y d :=
    hf (y,d) fun h => hd (y,d) h e he hne ⟨(x,i,j), hq', hy, hp⟩
  have h₁ : (x,i) ∈ plaqLinks x i j := base_mem_plaqLinks _ _ _
  have h₂ : (latticeShift x i,j) ∈ plaqLinks x i j := by simp [plaqLinks]
  have h₃ : (latticeShift x j,i) ∈ plaqLinks x i j := by simp [plaqLinks]
  have h₄ : (x,j) ∈ plaqLinks x i j := by simp [plaqLinks]
  have n₁₂ : (x,i) ≠ (latticeShift x i,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  have n₁₃ : (x,i) ≠ (latticeShift x j,i) :=
    fun h => latticeShift_ne_self hL x j (Prod.ext_iff.mp h).1.symm
  have n₁₄ : (x,i) ≠ (x,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  have n₂₃ : (latticeShift x i,j) ≠ (latticeShift x j,i) :=
    fun h => hij.ne (Prod.ext_iff.mp h).2.symm
  have n₂₄ : (latticeShift x i,j) ≠ (x,j) :=
    fun h => latticeShift_ne_self hL x i (Prod.ext_iff.mp h).1
  have n₃₄ : (latticeShift x j,i) ≠ (x,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  change Mix p a (plaquetteHolonomy U x i j) (plaquetteHolonomy V x i j)
    (plaquetteHolonomy W x i j)
  unfold plaquetteHolonomy
  change e ∈ plaqLinks x i j at hp
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · obtain ⟨b,b'⟩ := fixed _ _ h₂ n₁₂.symm
    obtain ⟨c,c'⟩ := fixed _ _ h₃ n₁₃.symm
    obtain ⟨d,d'⟩ := fixed _ _ h₄ n₁₄.symm
    rw [b,b',c,c',d,d']
    exact (((hm _ he).right _).right _).right _
  · obtain ⟨b,b'⟩ := fixed _ _ h₁ n₁₂
    obtain ⟨c,c'⟩ := fixed _ _ h₃ n₂₃.symm
    obtain ⟨d,d'⟩ := fixed _ _ h₄ n₂₄.symm
    rw [b,b',c,c',d,d']
    exact (((hm _ he).left _).right _).right _
  · obtain ⟨b,b'⟩ := fixed _ _ h₁ n₁₃
    obtain ⟨c,c'⟩ := fixed _ _ h₂ n₂₃
    obtain ⟨d,d'⟩ := fixed _ _ h₄ n₃₄.symm
    rw [b,b',c,c',d,d']
    exact ((hm _ he).inv.left _).right _
  · obtain ⟨b,b'⟩ := fixed _ _ h₁ n₁₄
    obtain ⟨c,c'⟩ := fixed _ _ h₂ n₂₄
    obtain ⟨d,d'⟩ := fixed _ _ h₃ n₃₄
    rw [b,b',c,c',d,d']
    exact (hm _ he).inv.left _

theorem incident_linear (hL : 2 ≤ L) (q : FaceId L) (hq : q ∈ faces L)
    (e : Link L) (he : e ∈ plaqLinks q.1 q.2.1 q.2.2) :
    LinearAt e (face q.1 q.2.1 q.2.2) := by
  intro g a hg u
  have hm : Mix (1/2) a (hol (turn e g u) q) (hol (turn e g⁻¹ u) q) (hol u q) := by
    refine mix_incident (s:={e}) hL (by simp) ?_ ?_ q hq e (Finset.mem_singleton_self _) he
    · intro b hb
      have hb' := Finset.mem_singleton.mp hb
      subst b
      rw [on_link,on_link]
      simpa only [one_mul] using hg.right (u e.1 e.2)
    · intro b hb
      exact ⟨off_link e g u b (by simpa using hb),off_link e g⁻¹ u b (by simpa using hb)⟩
  change halfReTr (hol (turn e g u) q) + halfReTr (hol (turn e g⁻¹ u) q) =
    2*a*halfReTr (hol u q)
  linarith only [hm.trace]

def term (w : FaceId L → ℝ) (q : FaceId L) : C(Ω,ℝ) :=
  w q • face q.1 q.2.1 q.2.2

def traces (w : FaceId L → ℝ) : C(Ω,ℝ) := ∑ q ∈ faces L, term w q

def part (w : FaceId L → ℝ) (e : Link L) : C(Ω,ℝ) :=
  ∑ q ∈ faces L, if e ∈ plaqLinks q.1 q.2.1 q.2.2 then term w q else 0

theorem term_off (w : FaceId L → ℝ) (q : FaceId L) (e : Link L)
    (he : e ∉ plaqLinks q.1 q.2.1 q.2.2) :
    Supports ({e} : Finset (Link L))ᶜ (term w q) := by
  intro u v huv
  have hh := contribution_congr (U:=u) (W:=v) (q:=q) fun b hb =>
    huv b (Finset.mem_compl.mpr fun h => he ((Finset.mem_singleton.mp h) ▸ hb))
  change w q * halfReTr (hol u q) = w q * halfReTr (hol v q)
  unfold contribution at hh
  exact congrArg (w q * ·) (by linarith only [hh] : halfReTr (hol u q) = halfReTr (hol v q))

theorem part_linear (hL : 2 ≤ L) (w : FaceId L → ℝ) (e : Link L) :
    LinearAt e (part w e) := by
  intro g a hg u
  simp only [part,ContinuousMap.sum_apply,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases he : e ∈ plaqLinks q.1 q.2.1 q.2.2
  · simp only [if_pos he,term, ContinuousMap.smul_apply,smul_eq_mul,← mul_add]
    rw [incident_linear hL q hq e he g a hg u]
    ring
  · simp [he]

theorem part_rest (w : FaceId L → ℝ) (e : Link L) :
    Supports ({e} : Finset (Link L))ᶜ (traces w - part w e : C(Ω,ℝ)) := by
  intro u v huv
  simp only [traces,part,ContinuousMap.sub_apply,ContinuousMap.sum_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases he : e ∈ plaqLinks q.1 q.2.1 q.2.2
  · simp [he]
  · simp only [if_neg he,ContinuousMap.zero_apply,sub_zero]
    exact term_off w q e he u v huv

theorem part_remote (w : FaceId L → ℝ) (e b : Link L) (hn : ¬ coface e b) :
    Supports ({b} : Finset (Link L))ᶜ (part w e) := by
  intro u v huv
  simp only [part,ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases he : e ∈ plaqLinks q.1 q.2.1 q.2.2
  · simp only [if_pos he]
    exact term_off w q b (fun hb => hn ⟨q,hq,he,hb⟩) u v huv
  · simp [he]

/-- Full four-dimensional signed trace combination. Every plaquette
incident to the marked link contributes at once, in its actual orientation. -/
theorem trace_sum (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (s : Finset (Link L)) (hs : s ⊆ S) (w : FaceId L → ℝ) (Y : C(Ω,ℝ))
    (hy : ∀ e ∈ s, Supports ({e} : Finset (Link L))ᶜ Y) :
    ∑ e : s, total β S x (part w e.val * part w e.val) ≤
      cost β * (65 * total β S x ((traces w-Y)*(traces w-Y))) := by
  refine local_sum β hL S x s hs (traces w-Y) (fun e => part w e.val)
    (fun e => part_linear hL w e.val) ?_ (fun e b _ => part_remote w e.val b.val)
  intro e
  rw [sub_right_comm]
  intro u v huv
  exact congrArg₂ (· - ·) (part_rest w e.val u v huv) (hy e.val e.property u v huv)

theorem four (hL : 2 ≤ L) (q : FaceId L) (hq : q ∈ faces L) :
    (plaqLinks q.1 q.2.1 q.2.2).card = 4 := by
  obtain ⟨x,i,j⟩ := q
  have hij : i < j := (faces_mem _).mp hq
  have n₁₂ : (x,i) ≠ (latticeShift x i,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  have n₁₃ : (x,i) ≠ (latticeShift x j,i) :=
    fun h => latticeShift_ne_self hL x j (Prod.ext_iff.mp h).1.symm
  have n₁₄ : (x,i) ≠ (x,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  have n₂₃ : (latticeShift x i,j) ≠ (latticeShift x j,i) :=
    fun h => hij.ne (Prod.ext_iff.mp h).2.symm
  have n₂₄ : (latticeShift x i,j) ≠ (x,j) :=
    fun h => latticeShift_ne_self hL x i (Prod.ext_iff.mp h).1
  have n₃₄ : (latticeShift x j,i) ≠ (x,j) := fun h => hij.ne (Prod.ext_iff.mp h).2
  change (plaqLinks x i j).card = 4
  rw [plaqLinks, Finset.card_insert_of_notMem (by simp [n₁₂,n₁₃,n₁₄]),
    Finset.card_insert_of_notMem (by simp [n₂₃,n₂₄]),
    Finset.card_insert_of_notMem (by simp [n₃₄]), Finset.card_singleton]

def Covered (s : Finset (Link L)) (w : FaceId L → ℝ) : Prop :=
  ∀ q ∈ faces L, w q ≠ 0 → plaqLinks q.1 q.2.1 q.2.2 ⊆ s

theorem recover (hL : 2 ≤ L) (s : Finset (Link L)) (w : FaceId L → ℝ) (hc : Covered s w) :
    ∑ e ∈ s, part w e = (4:ℝ) • traces w := by
  unfold part traces
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hz : w q = 0
  · simp [term,hz]
  have he : s.filter (fun e => e ∈ plaqLinks q.1 q.2.1 q.2.2) =
      plaqLinks q.1 q.2.1 q.2.2 := by
    ext e
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => hc q hq hz h))
  rw [← Finset.sum_filter, he, Finset.sum_const, four hL q hq]
  norm_cast

theorem trace_energy (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (s : Finset (Link L)) (w : FaceId L → ℝ) (hc : Covered s w) :
    16 * total β S x (traces w * traces w) ≤ (s.card:ℝ) *
      ∑ e : s, total β S x (part w e.val * part w e.val) := by
  have ht := coherent β S x s (part w)
  dsimp only at ht
  have he : ((4:ℝ) • traces w) * ((4:ℝ) • traces w) =
      (16:ℝ) • (traces w * traces w) := by
    ext u
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [recover hL s w hc, he, map_smul, smul_eq_mul] at ht
  rw [Finset.sum_coe_sort s (fun e => total β S x (part w e * part w e))]
  exact ht

theorem short_cost (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (s : Finset (Link L)) (hs : s ⊆ S) (w : FaceId L → ℝ)
    (Z U V : C(Ω,ℝ)) (hz : ∀ e ∈ s, Supports ({e} : Finset (Link L))ᶜ Z)
    (hv : ∀ e ∈ s, Supports ({e} : Finset (Link L))ᶜ V)
    (δ : ℝ) (hδ : total β S x ((U-V)*(U-V)) < δ * total β S x (U*U)) :
    let W := traces w + Z
    let T := total β S x
    let E := T ((U-W)*(U-W))
    (∑ e : s, T (part w e.val * part w e.val)) <
      130 * cost β * (E + δ*T (U*U)) ∧
    (Covered s w → 4 * T ((U-Z)*(U-Z)) ≤
      8*E + 65*(s.card:ℝ)*cost β * (E + δ*T (U*U))) := by
  intro W T E
  have ha := trace_sum β hL S x s hs w (V-Z) fun e he u v huv =>
    congrArg₂ (· - ·) (hv e he u v huv) (hz e he u v huv)
  rw [show traces w - (V-Z) = W-V by unfold W; abel] at ha
  have ht := Chunk.triangle β S x W U V
  rw [show (W-U)*(W-U) = (U-W)*(U-W) by ring,
    show (V-U)*(V-U) = (U-V)*(U-V) by ring] at ht
  have hsum : (∑ e : s, T (part w e.val * part w e.val)) <
      130 * cost β * (E + δ*T (U*U)) := by
    apply lt_of_le_of_lt ha
    unfold E T
    linarith only [mul_le_mul_of_nonneg_left ht (cost_pos β).le,
      mul_lt_mul_of_pos_left hδ (cost_pos β)]
  refine ⟨hsum,fun hc => ?_⟩
  have hle := (trace_energy β hL S x s w hc).trans
    (mul_le_mul_of_nonneg_left hsum.le (Nat.cast_nonneg s.card))
  have hd := Chunk.triangle β S x U W Z
  rw [show (Z-W)*(Z-W) = traces w * traces w by unfold W; ring] at hd
  unfold E T
  unfold E T at hle
  linarith only [hle,hd]

variable {n h : ℕ} [NeZero (n*h)]
local notation "Λ" => LatticeConfig 2 (n*h)

/-- One predictor controls all partial sums of signed plaquette traces,
including those meeting on a marked link. The background Z is arbitrary
away from the marks. -/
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
      ∀ s ⊆ spatialRow (cutTime h j a), ∀ (w : FaceId (n*h) → ℝ) (Z : C(Λ,ℝ)),
      (∀ e ∈ s, Supports ({e} : Finset (Link (n*h)))ᶜ Z) →
      let W := traces w + Z
      let T := total β S x
      let err := T ((Q a-W)*(Q a-W))
      (∑ e : s, T (part w e.val * part w e.val)) <
        130 * cost β * (err + stepPrice h * E a) ∧
      (Covered s w → 4 * T ((Q a-Z)*(Q a-Z)) ≤
        8*err + 65*(s.card:ℝ)*cost β * (err + stepPrice h * E a)) := by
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
  intro s hs w Z hZ
  let V := Q (a+1)
  have hsub : s ⊆ S := fun e he => (Finset.mem_sdiff.mp
    (cut_link hn hh i j a ha' e (hs he))).1
  have hv (e : Link (n*h)) (he : e ∈ s) : Supports ({e} : Finset (Link (n*h)))ᶜ V := by
    intro u v huv
    apply (hr (a+1) ha').1 u v
    intro b hb
    refine huv b (Finset.mem_compl.mpr fun he' => ?_)
    exact (Finset.mem_sdiff.mp (cut_link hn hh i j a ha' e (hs he))).2
      ((Finset.mem_singleton.mp he') ▸ hb)
  have hcov : total β S x (Q a*V) = total β S x (V*V) :=
    row_cov β S (B \ A) x X (Nat.le_succ a)
  have hδ : total β S x ((Q a-V)*(Q a-V)) < stepPrice h * E a := by
    have ht := square_total β S x (Q a) V 1
    rw [one_smul,one_pow,one_mul,mul_one,hcov] at ht
    have hd : E a - E (a+1) < stepPrice h * E a := (div_lt_iff₀ hu₄).mp hu
    unfold E at hd ⊢
    unfold V at ht ⊢
    linarith only [ht,hd]
  exact short_cost β (by have := Nat.mul_le_mul hn hh; omega) S x s hsub w Z
    (Q a) V hZ hv (stepPrice h) hδ

def bill (β : ℝ) (M : ℕ) := 65 * (M:ℝ) * cost β

/-- A violating pair has one row predictor separated from all affine
linear combinations of plaquette traces within this budget. -/
theorem exclusion (β : ℝ) (hn : 8 ≤ n) (hh : 4 ≤ h) (i j : Fin n)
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
      ∀ s ⊆ spatialRow (cutTime h j a), ∀ (w : FaceId (n*h) → ℝ) (z : ℝ),
      Covered s w → bill β s.card * stepPrice h ≤ 2 →
      let W := traces w + ContinuousMap.const Λ z
      2 * E a ≤ (8 + bill β s.card) * total β S x ((Q a-W)*(Q a-W)) := by
  intro A B S Q E hx hy hq hz hbad
  obtain ⟨a,ha',hu,hqu,hzu,he,hs⟩ := obstruction β hn hh i j ha hord x X Y hx hy hq hz hbad
  refine ⟨a,ha',hu,hqu,hzu,he,?_⟩
  intro s hrow w z hc hbudget W
  let Z := ContinuousMap.const Λ z
  have ht := (hs s hrow w Z (fun _ _ _ _ _ => rfl)).2 hc
  have hm : total β S x (Q a) = 0 := by rw [total_eq,hzu,zero_mul]
  have hc₀ : total β S x (Q a * Z) = 0 := by
    rw [show Q a * Z = z • Q a by ext u; exact mul_comm _ _,map_smul,hm,smul_zero]
  have hh₀ : E a ≤ total β S x ((Q a-Z)*(Q a-Z)) := by
    have ht' := square_total β S x (Q a) Z 1
    rw [one_smul,one_pow,one_mul,mul_one,hc₀,mul_zero,sub_zero] at ht'
    exact le_trans (le_add_of_nonneg_right (total_nonneg β S x (Z*Z)
      (fun _ => mul_self_nonneg _))) ht'.symm.le
  have hf := mul_le_mul_of_nonneg_right hbudget he.le
  change 4 * total β S x ((Q a-Z)*(Q a-Z)) ≤ 8 * total β S x ((Q a-W)*(Q a-W)) +
    bill β s.card * (total β S x ((Q a-W)*(Q a-W)) + stepPrice h * E a) at ht
  linarith only [ht,hh₀,hf]

end Short
end R35.Twist
