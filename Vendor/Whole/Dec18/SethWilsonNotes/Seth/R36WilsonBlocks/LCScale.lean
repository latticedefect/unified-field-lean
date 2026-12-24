import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCWilson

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

private theorem scaled_fan (N : ℕ) (a : Fin (N+1) → ℝ) (r : ℝ) :
    fan N (fun i => r * a i) = r • fan N a := by
  ext q
  change (∑ i, hat N i q * (r * a i)) = r * ∑ i, hat N i q * a i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The finite coefficient test controls every continuous class function
of the plaquette. The same second observable is used throughout. -/
theorem coarse_threshold (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ S)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (Y : C(Ω, ℝ)) (hy : Avoids {(z,1)} Y)
    (hb : ∀ a : Fin (N+1) → ℝ,
      signedPair β S (3/8) ((fan N a).comp (faceMap z)) Y x ≤ 0)
    (g : C(SUN 2, ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) :
    signedPair β S (2/5) (g.comp (faceMap z)) Y x ≤ 0 := by
  let a := fun i => binMean (hat N i) g
  let A := (fan N a).comp (faceMap z)
  let d : ℝ := 3/8
  let c : ℝ := 2/5
  have hd : 0 < d := by norm_num [d]
  refine square_transfer β S x _ A Y ((99/100:ℝ)^2) c d (by norm_num)
    (by norm_num [c]) hd (by norm_num [c,d])
    (coarse_square β S x hL z hs N hN hn g hg Y hy c) ?_
  let B := (fan N (fun i => (c/d) * a i)).comp (faceMap z)
  have hsc : d • B = c • A := by
    unfold B
    rw [scaled_fan]
    change d • ((c/d) • A) = _
    rw [smul_smul, mul_div_cancel₀ _ hd.ne']
  rw [← hsc, signed_total]
  have hv (G J : C(Ω, ℝ)) : (d • G)*(d • J) = (d*d) • (G*J) := by
    ext u
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  simp only [hv, map_smul, smul_eq_mul]
  have hu : 2 * total β S x (B*Y) ≤ d * (total β S x (B*B) + total β S x (Y*Y)) :=
    (signed_total β x S d B Y).mp (hb (fun i => (c/d) * a i))
  linarith only [mul_le_mul_of_nonneg_left hu (mul_self_nonneg d)]

/-- Testing every coefficient vector of one fan on the end plaquette
suffices for the nested pair. -/
theorem nested_fan (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (z : LatticeSite L) (m : ℕ) (hm : 4 ≤ m) (hl : m < L)
    (hs : runLinks z 0 m ⊆ S) (he : (pt z 0 m, (1:Fin 4)) ∈ S)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (Y : C(Ω, ℝ)) (hy : Avoids (runLinks z 0 m) Y) (hy' : Avoids {(pt z 0 m,1)} Y)
    (hp : spreadPrice β m ≤ 1/25)
    (hb : ∀ a : Fin (N+1) → ℝ,
      signedPair β S (3/8) ((fan N a).comp (faceMap (pt z 0 m))) Y x ≤ 0)
    (f : C(SUN 2 × SUN 2, ℝ)) (hf : Simultaneous f) :
    signedPair β S (15/34) (nestedPair z m f) Y x ≤ 0 := by
  refine nested_threshold β S x z m hm hl hs Y hy hp ?_ f hf
  intro g hg
  exact coarse_threshold β S x (by omega) (pt z 0 m) he N hN hn Y hy' hb g hg


/-- Weighted Gram form on finitely many actual Wilson probes. -/
def gramValue {ι : Type} [Fintype ι] (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (X : ι → C(Ω,ℝ)) (a : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (a i * a j) * total β S x (X i * X j)

theorem gram_value {ι : Type} [Fintype ι] (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (X : ι → C(Ω,ℝ)) (a : ι → ℝ) :
    let F := ∑ i, a i • X i
    gramValue β S x X a = total β S x (F * F) := by
  intro F
  have he (i j : ι) : (a i • X i) * (a j • X j) = (a i * a j) • (X i * X j) := by
    ext u
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  simp only [gramValue, F, Finset.sum_mul, Finset.mul_sum, he, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_comm

-- PORT: `response` in the source; renamed because `RSLayer` declares `R35.Twist.response` too.
def rowResponse (β : ℝ) (S R : Finset (Link L)) (x : Ω) (X : C(Ω,ℝ)) : C(Ω,ℝ) :=
  conditionalMean β R X - ContinuousMap.const Ω (conditionalMean β S X x)

theorem response_cross (β : ℝ) (S R : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (X Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) (hz : conditionalMean β S Y x = 0) :
    total β S x (X * Y) = total β S x (rowResponse β S R x X * Y) := by
  have hn : total β S x Y = 0 := by rw [total_eq, hz, zero_mul]
  have hu (v : ℝ) : ContinuousMap.const Ω v * Y = v • Y := by ext u; rfl
  rw [rowResponse, sub_mul, map_sub, hu, map_smul, hn, smul_zero, sub_zero]
  have he (F : C(Ω,ℝ)) : total β S x (F * Y) =
      refresh S (Y * refresh R (F * mass β)) x := by
    rw [← pull R Y _ hy, haar_union, Finset.union_eq_left.mpr hr, mul_comm F, ← mul_assoc]
    rfl
  rw [he, he, mean_fiber β R X]

theorem gram_sign {ι : Type} [Fintype ι] (β : ℝ) (S R : Finset (Link L)) (x : Ω)
    (hr : R ⊆ S) (X : ι → C(Ω,ℝ)) (d : ℝ) (hd : 0 < d)
    (hb : ∀ a, gramValue β S x (fun i => rowResponse β S R x (X i)) a ≤
      d^2 * gramValue β S x X a)
    (Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) (hz : conditionalMean β S Y x = 0) (a : ι → ℝ) :
    signedPair β S d (∑ i, a i • X i) Y x ≤ 0 := by
  let F := ∑ i, a i • X i
  let A := ∑ i, a i • rowResponse β S R x (X i)
  have he : total β S x (F * Y) = total β S x (A * Y) := by
    simp only [F, A, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (a i • ·) (response_cross β S R x hr (X i) Y hy hz)
  have h := hb a
  rw [gram_value, gram_value] at h
  change total β S x (A*A) ≤ d^2 * total β S x (F*F) at h
  have hv := total_nonneg β S x ((d • Y - A)*(d • Y - A)) (fun _ => mul_self_nonneg _)
  rw [square_total, mul_comm Y A] at hv
  change signedPair β S d F Y x ≤ 0
  rw [signed_total, he]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hv, h]

def phaseProbes (z : LatticeSite L) (N : ℕ) (i : Fin (N+1)) : C(Ω,ℝ) :=
  (hat N i).comp (faceMap z)

/-- One finite quadratic form in the actual Wilson law, independent of Y. -/
def PhaseGram (β : ℝ) (S R : Finset (Link L)) (x : Ω) (z : LatticeSite L) (N : ℕ) : Prop :=
  ∀ a : Fin (N+1) → ℝ,
    gramValue β S x (fun i => rowResponse β S R x (phaseProbes z N i)) a ≤
      (3/8:ℝ)^2 * gramValue β S x (phaseProbes z N) a

theorem fan_from_gram (β : ℝ) (S R : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (z : LatticeSite L) (N : ℕ) (hb : PhaseGram β S R x z N)
    (Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) (hz : conditionalMean β S Y x = 0)
    (a : Fin (N+1) → ℝ) : signedPair β S (3/8) ((fan N a).comp (faceMap z)) Y x ≤ 0 := by
  have he : (fan N a).comp (faceMap z) = ∑ i, a i • phaseProbes z N i := by
    ext u
    rw [ContinuousMap.sum_apply]
    change (∑ i, hat N i (faceMap z u) * a i) = ∑ i, a i * hat N i (faceMap z u)
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  exact gram_sign β S R x hr (phaseProbes z N) _ (by norm_num) hb Y hy hz a

theorem class_from_gram (β : ℝ) (S R : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (hr : R ⊆ S) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ R)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (hb : PhaseGram β S R x z N)
    (Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) (hz : conditionalMean β S Y x = 0)
    (g : C(SUN 2,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) :
    signedPair β S (2/5) (g.comp (faceMap z)) Y x ≤ 0 := by
  refine coarse_threshold β S x hL z (hr hs) N hN hn Y ?_
    (fan_from_gram β S R x hr z N hb Y hy hz) g hg
  intro u v huv
  exact hy u v fun e he => huv e (fun hw => Finset.mem_compl.mp he
    ((Finset.singleton_subset_iff.mpr hs) hw))


/-- Leave only the opposite spatial rim and the pinned exterior fixed. -/
def interiorOf (A B : Finset (Link L)) := (A ∪ B) \ spatialRim 0 B A

theorem interior_in (A B : Finset (Link L)) : B ⊆ interiorOf A B := by
  intro e he
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ he, fun hw => ?_⟩
  exact Finset.mem_compl.mp (rim_out _ _ (Finset.mem_inter.mp (Finset.mem_filter.mp hw).1).1) he

theorem nested_gram {n h : ℕ} [NeZero (n*h)] (β : ℝ) (i j : Fin n)
    (x : LatticeConfig 2 (n*h)) (z : LatticeSite (n*h)) (m : ℕ)
    (ht : Hits h j (z 0)) (hm : 4 ≤ m) (hl : m < n*h)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (hp : spreadPrice β m ≤ 1/25) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    PhaseGram β (A ∪ B) (interiorOf A B) x (pt z 0 m) N →
    ∀ Y : C(LatticeConfig 2 (n*h),ℝ), Supports (spatialRim 0 B A) Y →
    conditionalMean β (A ∪ B) Y x = 0 →
    ∀ f : C(SUN 2 × SUN 2, ℝ), Simultaneous f →
    signedPair β (A ∪ B) (15/34) (nestedPair z m f) Y x ≤ 0 := by
  intro A B hb Y hy hz f hf
  have hr : interiorOf A B ⊆ A ∪ B := Finset.sdiff_subset
  have hy' : Supports (interiorOf A B)ᶜ Y := by
    intro u v huv
    exact hy u v fun e he => huv e (Finset.mem_compl.mpr
      fun h => (Finset.mem_sdiff.mp h).2 he)
  have hs (k : ℕ) : (pt z 0 k, (1:Fin 4)) ∈ interiorOf A B := by
    apply interior_in
    rw [mem_mask]
    change Hits h j (pt z 0 k 0)
    simp only [pt, Pi.add_apply, Pi.single_eq_same, Nat.cast_zero,
      Pi.single_eq_of_ne (by decide : (0:Fin 4) ≠ 1), add_zero]
    exact ht
  have hsub : runLinks z 0 m ⊆ interiorOf A B := by
    intro e he
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp he
    exact hs r
  refine nested_threshold β (A ∪ B) x z m hm hl (hsub.trans hr) Y ?_ hp
    (class_from_gram β _ _ x (by omega) hr _ (hs m) N hN hn hb Y hy' hz) f hf
  intro u v huv
  exact hy' u v fun e he => huv e fun h => Finset.mem_compl.mp he (hsub h)


/-- No Wilson estimate is assumed for these class functions. -/
def NullMoments (N : ℕ) (g : C(SUN 2,ℝ)) : Prop :=
  ∀ i : Fin (N+1), (∫ p, hat N i p * g p ∂(sunHaar 2)) = 0

theorem null_square (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ S)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (g : C(SUN 2,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) (hnul : NullMoments N g)
    (Y : C(Ω,ℝ)) (hy : Avoids {(z,1)} Y) (c : ℝ) :
    let X := g.comp (faceMap z)
    (99/100:ℝ)^2 * total β S x (Y*Y) ≤ total β S x ((c • X - Y)*(c • X - Y)) := by
  intro X
  have ha : (fan N (fun i => binMean (hat N i) g)).comp (faceMap z) = 0 := by
    ext u
    unfold NullMoments at hnul
    simp only [fan, ContinuousMap.comp_apply, ContinuousMap.coe_mk, binMean,
      hnul, zero_div, mul_zero, Finset.sum_const_zero, ContinuousMap.zero_apply]
  have ht := coarse_square β S x hL z hs N hN hn g hg Y hy c
  dsimp only at ht
  rw [ha, smul_zero, zero_sub, neg_mul_neg] at ht
  exact ht

theorem class_tail (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ S)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (g : C(SUN 2,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) (hnul : NullMoments N g)
    (Y : C(Ω,ℝ)) (hy : Avoids {(z,1)} Y) :
    signedPair β S (1/7) (g.comp (faceMap z)) Y x ≤ 0 := by
  have ht := null_square β S x hL z hs N hN hn g hg hnul Y hy (1/7)
  dsimp only at ht
  rw [square_total] at ht
  rw [signed_total]
  linarith only [ht, total_nonneg β S x (Y*Y) (fun _ => mul_self_nonneg _)]

theorem nested_tail (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (z : LatticeSite L) (m : ℕ) (hm : 4 ≤ m) (hl : m < L)
    (hs : runLinks z 0 m ⊆ S) (he : (pt z 0 m, (1:Fin 4)) ∈ S)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (Y : C(Ω, ℝ)) (hy : Avoids (runLinks z 0 m) Y) (hy' : Avoids {(pt z 0 m,1)} Y)
    (hp : spreadPrice β m ≤ 1/25)
    (f : C(SUN 2 × SUN 2, ℝ)) (hf : Simultaneous f)
    (hnul : NullMoments N (edgeAverage f)) :
    signedPair β S (1/4) (nestedPair z m f) Y x ≤ 0 := by
  let A := endFace z m (edgeAverage f)
  have ha := null_square β S x (by omega) (pt z 0 m) he N hN hn _
    (edgeAverage_conj f hf) hnul Y hy' (1/4)
  have hu := nested_square β S x z m hm hl hs f hf Y hy (1/4)
  have hm' : 24/25 ≤ spreadFloor β m := by
    unfold spreadFloor
    linarith only [hp, Real.add_one_le_exp (-(spreadPrice β m))]
  have hb := (mul_le_mul ha hm' (by norm_num : (0:ℝ) ≤ 24/25)
    (total_nonneg β S x (((1/4:ℝ) • A - Y)*((1/4:ℝ) • A - Y))
      (fun _ => mul_self_nonneg _)))
  rw [mul_comm _ (spreadFloor β m)] at hb
  have ht := hb.trans hu
  rw [square_total] at ht
  rw [signed_total]
  linarith only [ht, total_nonneg β S x (Y*Y) (fun _ => mul_self_nonneg _)]


open scoped Topology

def phaseCount (β : ℝ) : ℕ := ⌈1600 * Real.pi * |β|⌉₊ + 1

/-- Both conclusions hold for all compatible volumes at once.
The number of coefficients depends only on the coupling. -/
theorem physical_angles (β : ℕ → ℝ) (h : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ h k)
    (hr : Tendsto (fun k => |β k| / (h k:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (z : LatticeSite (n*h k)) (m : ℕ),
      Hits (h k) j (z 0) → h k ≤ m → m < n*h k →
      ∀ (Y : C(LatticeConfig 2 (n*h k), ℝ)) (f : C(SUN 2 × SUN 2, ℝ)), Simultaneous f →
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let N := phaseCount (β k)
      Supports (spatialRim 0 B A) Y →
      (NullMoments N (edgeAverage f) →
        signedPair (β k) (A ∪ B) (1/4) (nestedPair z m f) Y x ≤ 0) ∧
      (PhaseGram (β k) (A ∪ B) (interiorOf A B) x (pt z 0 m) N →
        conditionalMean (β k) (A ∪ B) Y x = 0 →
        signedPair (β k) (A ∪ B) (15/34) (nestedPair z m f) Y x ≤ 0) := by
  filter_upwards [hh, price_eventually β h hr (1/5) (by norm_num)] with k hk hb
  intro n _ i j x z m ht hm hl Y f hf A B N hy
  have hN : 0 < N := Nat.succ_pos _
  have hn : 1600 * Real.pi * |β k| ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hp : spreadPrice (β k) m ≤ 1/25 := by
    have h₀ : (0:ℝ) < h k := by exact_mod_cast (by omega : 0 < h k)
    have hle : spreadPrice (β k) m ≤ spreadPrice (β k) (h k) :=
      div_le_div_of_nonneg_left (by positivity) h₀ (by exact_mod_cast hm)
    exact hle.trans (hb.trans (by norm_num))
  have hs (r : ℕ) : (pt z 0 r, (1:Fin 4)) ∈ B := by
    rw [mem_mask]
    change Hits (h k) j (pt z 0 r 0)
    simp only [pt, Pi.add_apply, Pi.single_eq_same, Nat.cast_zero,
      Pi.single_eq_of_ne (by decide : (0:Fin 4) ≠ 1), add_zero]
    exact ht
  have hsub : runLinks z 0 m ⊆ B := by
    intro e he
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp he
    exact hs r
  have hav (s : Finset (Link (n*h k))) (h₀ : s ⊆ B) : Avoids s Y := by
    intro u v huv
    refine hy u v fun e he => huv e fun hw => ?_
    exact Finset.mem_compl.mp (rim_out _ _ (Finset.mem_inter.mp
      (Finset.mem_filter.mp he).1).1) (h₀ hw)
  refine ⟨nested_tail (β k) (A ∪ B) x z m (hk.trans hm) hl
    (fun e he => Finset.mem_union_right _ (hsub he)) (Finset.mem_union_right _ (hs m))
    N hN hn Y (hav _ hsub) (hav _ (Finset.singleton_subset_iff.mpr (hs m))) hp f hf, ?_⟩
  intro hg hz
  exact nested_gram (β k) i j x z m ht (hk.trans hm) hl N hN hn hp hg Y hy hz f hf

end R35.Twist
