import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VTApply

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


theorem nested_sum {n h : ℕ} [NeZero (n*h)] (β : ℝ) (i j : Fin n)
    (x : LatticeConfig 2 (n*h)) (z : LatticeSite (n*h)) (m : ℕ)
    (ht : Hits h j (z 0)) (hm : 4 ≤ m) (hl : m < n*h)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (hp : spreadPrice β m ≤ 1/25) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    responseSum β (A ∪ B) (interiorOf A B) x (pt z 0 m) N ≤ 9/64 →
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
    (class_from_sum β _ _ x (by omega) hr _ (hs m) N hN hn hb Y hy' hz) f hf
  intro u v huv
  exact hy' u v fun e he => huv e fun h => Finset.mem_compl.mp he (hsub h)


open scoped Topology

/-- All compatible volumes at once. Only the response estimate for the
terminal face depends on the remaining Wilson mixing question. -/
theorem physical_sum (β : ℕ → ℝ) (h : ℕ → ℕ)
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
      conditionalMean (β k) (A ∪ B) Y x = 0 →
      responseSum (β k) (A ∪ B) (interiorOf A B) x (pt z 0 m) N ≤ 9/64 →
      signedPair (β k) (A ∪ B) (15/34) (nestedPair z m f) Y x ≤ 0 := by
  filter_upwards [hh, price_eventually β h hr (1/5) (by norm_num)] with k hk hb
  intro n _ i j x z m ht hm hl Y f hf A B N hy hz hbnd
  have hN : 0 < N := Nat.succ_pos _
  have hn : 1600 * Real.pi * |β k| ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hp : spreadPrice (β k) m ≤ 1/25 := by
    have h₀ : (0:ℝ) < h k := by exact_mod_cast (by omega : 0 < h k)
    have hle : spreadPrice (β k) m ≤ spreadPrice (β k) (h k) :=
      div_le_div_of_nonneg_left (by positivity) h₀ (by exact_mod_cast hm)
    exact hle.trans (hb.trans (by norm_num))
  exact nested_sum (β k) i j x z m ht (hk.trans hm) hl N hN hn hp hbnd Y hy hz f hf


theorem sum_count (β : ℝ) (S R : Finset (Link L)) (x : Ω)
    (hr : R ⊆ S) (z : LatticeSite L) (N : ℕ) : responseSum β S R x z N ≤ N := by
  let T := total β S x
  let P := phaseProbes z N
  let d := refresh S (mass β) x
  have hd : 0 < d := pinned_mass_pos β S x
  have h1 : T 1 = d := by
    rw [show (1 : C(Ω,ℝ)) = ContinuousMap.const Ω (1:ℝ) by ext u; rfl]
    exact (total_const β S x 1).trans (one_mul _)
  have h (i : Fin (N+1)) : responseCharge β S R x (P i) ≤ 1 - T (P i)/d := by
    let X := P i
    let q := conditionalMean β R X
    have hx : T (X*X) ≤ T X := by
      apply total_mono
      intro u
      have hu : X u ≤ 1 := (Finset.single_le_sum (s := Finset.univ)
        (f := fun j => P j u) (fun j _ => probe_nonneg z N j u)
        (Finset.mem_univ i)).trans_eq (hat_sum N (faceMap z u))
      exact mul_le_of_le_one_right (probe_nonneg z N i u) hu
    have hq : T (X*q) = T (q*q) := sub_cross β S R x hr X q (mean_outside β R X)
    have hv : T (q*q) ≤ T X := by
      have hb := total_nonneg β S x (((1:ℝ) • X - q)*((1:ℝ) • X - q))
        (fun _ => mul_self_nonneg _)
      have hb' := square_total β S x X q 1
      rw [one_smul] at hb' hb
      change 0 ≤ T ((X-q)*(X-q)) at hb
      change T ((X-q)*(X-q)) = _ at hb'
      dsimp only [T] at hb hb' hq hx ⊢
      linarith only [hb,hb',hq,hx]
    have hm : T X = conditionalMean β S X x * d := total_eq β S x X
    change T (rowResponse β S R x X * rowResponse β S R x X) / T X ≤ 1 - T X/d
    rcases (show 0 ≤ T X from total_nonneg β S x X (probe_nonneg z N i)).eq_or_lt with h0 | hp
    · rw [← h0,div_zero,zero_div,sub_zero]
      exact zero_le_one
    have he : T (rowResponse β S R x X * rowResponse β S R x X) =
        T (q*q) - conditionalMean β S X x * T X := response_energy β S R x hr X
    have ha : T X / d = conditionalMean β S X x := (div_eq_iff hd.ne').mpr hm
    rw [ha,div_le_iff₀ hp,he,sub_mul,one_mul]
    exact sub_le_sub hv le_rfl
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans_eq ?_
  unfold P
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← map_sum,probe_sum,h1,div_self hd.ne']
  simp

theorem sum_positive (β : ℝ) (S R : Finset (Link L)) (x : Ω) (z : LatticeSite L)
    (N : ℕ) : 0 ≤ responseSum β S R x z N := by
  exact Finset.sum_nonneg fun i _ => div_nonneg
    (total_nonneg β S x _ (fun _ => mul_self_nonneg _))
    (total_nonneg β S x _ (probe_nonneg z N i))

/-- If every successive layer with a large response loses at least its
specified fraction, only the sum of those fractions enters the criterion. -/
theorem layers_bound (β : ℝ) (S R : Finset (Link L)) (x : Ω)
    (hr : R ⊆ S) (z : LatticeSite L) (N d : ℕ) (D : ℕ → Finset (Link L))
    (hd : D d ⊆ R) (hm : Monotone D) (δ : ℕ → ℝ)
    (hb : Real.exp (-(∑ k ∈ Finset.range d, δ k)) * N ≤ 9/64)
    (hstep : ∀ k < d, 9/64 < responseSum β S (D k) x z N →
      δ k * responseSum β S (D k) x z N ≤ layerLoss β S (D (k+1)) (D k) x z N) :
    responseSum β S R x z N ≤ 9/64 := by
  by_contra! hfail
  let U := fun k => responseSum β S (D k) x z N
  have high (k : ℕ) (hk : k ≤ d) : 9/64 < U k :=
    hfail.trans_le (sum_mono β S R _ x hr ((hm hk).trans hd) z N)
  have hu (k : ℕ) (hk : k ≤ d) : U k ≤ Real.exp (-(∑ l ∈ Finset.range k, δ l)) * N := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero, Real.exp_zero, one_mul]
      exact sum_count β S _ x (((hm hk).trans hd).trans hr) z N
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have he : U (k+1) + layerLoss β S (D (k+1)) (D k) x z N = U k :=
        sum_drop β S _ _ x (((hm hk).trans hd).trans hr) (hm (Nat.le_succ k)) z N
      have hs : δ k * U k ≤ layerLoss β S (D (k+1)) (D k) x z N :=
        hstep k hk (high k hk')
      have hf := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-δ k))
        (show 0 ≤ U k from sum_positive β S (D k) x z N)
      have hv : U (k+1) ≤ Real.exp (-δ k) * U k := by linarith only [he,hs,hf]
      rw [Finset.sum_range_succ,neg_add_rev,Real.exp_add,mul_assoc]
      exact hv.trans (mul_le_mul_of_nonneg_left (ih hk') (Real.exp_pos _).le)
  exact (high d le_rfl).not_ge ((hu d le_rfl).trans hb)


theorem exclusive_distance {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (ha : ¬ Apart i j) (t u : ZMod (n*h))
    (ht : Hits h j t) (hti : ¬ Hits h i t) (hu : Hits h i u) (huj : ¬ Hits h j u)
    (k : ℕ) (hk : k < h) :
    t + (k : ZMod (n*h)) ≠ u ∧ u + (k : ZMod (n*h)) ≠ t := by
  have size := Nat.mul_le_mul_right h hn
  have forward (a b : Fin n) (p q : ZMod (n*h))
      (hab : a.val.succ = b.val ∨ a.val.succ = n + b.val)
      (hp : Hits h b p) (hpa : ¬ Hits h a p) (hq : Hits h a q) (hqb : ¬ Hits h b q) :
      p + (k : ZMod (n*h)) ≠ q ∧ q + (k : ZMod (n*h)) ≠ p := by
    have shift (r : ℕ) : ((b.val*h+r : ℕ) : ZMod (n*h)) =
        ((a.val*h+(h+r) : ℕ) : ZMod (n*h)) := by
      rw [← Nat.add_assoc, ← Nat.succ_mul]
      rcases hab with he | he
      · rw [he]
      · rw [he, Nat.add_mul, Nat.add_assoc]
        simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
    obtain ⟨s, hs, hsp⟩ := hp
    obtain ⟨r, hr, hrq⟩ := hq
    rw [shift] at hsp
    have hlow : 2*h-1 ≤ h+s := le_of_not_gt fun hlt => hpa ⟨h+s, hlt, hsp⟩
    have hhigh : r < h := by
      by_contra! hge
      apply hqb
      refine ⟨r-h, by omega, ?_⟩
      rw [shift, Nat.add_sub_of_le hge, hrq]
    have inj (v w : ℕ) (hv : v < n*h) (hw : w < n*h)
        (he : ((a.val*h+v : ℕ) : ZMod (n*h)) = ((a.val*h+w : ℕ) : ZMod (n*h))) :
        v = w := by
      rw [Nat.cast_add, Nat.cast_add] at he
      have hvw := congrArg ZMod.val (add_left_cancel he)
      rw [ZMod.val_natCast_of_lt hv, ZMod.val_natCast_of_lt hw] at hvw
      exact hvw
    constructor
    · intro he
      rw [← hsp, ← hrq, ← Nat.cast_add, Nat.add_assoc] at he
      have hbad := inj (h+s+k) r (by omega) (by omega) he
      omega
    · intro he
      rw [← hsp, ← hrq, ← Nat.cast_add, Nat.add_assoc] at he
      have hbad := inj (r+k) (h+s) (by omega) (by omega) he
      omega
  have hne : i ≠ j := fun he => hti (he.symm ▸ ht)
  unfold Apart at ha
  by_cases h : i.val.succ = j.val ∨ i.val.succ = n + j.val
  · exact forward i j t u h ht hti hu huj
  · exact (forward j i u t (by omega) hu huj ht hti).symm



/-- The time band of radius k, clipped to the original fiber. -/
def timeBand (S : Finset (Link L)) (t : ZMod L) (k : ℕ) : Finset (Link L) := by
  classical
  exact S.filter fun e => ∃ a : ℕ, a ≤ k ∧
    (t + (a : ZMod L) = e.1 0 ∨ e.1 0 + (a : ZMod L) = t)

omit [NeZero L] in
theorem band_mono (S : Finset (Link L)) (t : ZMod L) : Monotone (timeBand S t) := by
  intro j k hj e he
  unfold timeBand at *
  obtain ⟨hs,a,ha,h⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hs,a,ha.trans hj,h⟩

theorem band_inside {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (ha : ¬ Apart i j) (t : ZMod (n*h))
    (ht : Hits h j t) (hti : ¬ Hits h i t) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    timeBand (A ∪ B) t (h-1) ⊆ interiorOf A B := by
  intro A B e he
  unfold timeBand at he
  obtain ⟨hs,k,hk,heq⟩ := Finset.mem_filter.mp he
  refine Finset.mem_sdiff.mpr ⟨hs, fun hbad => ?_⟩
  have ho : e ∉ B := Finset.mem_compl.mp (rim_out B A
    (Finset.mem_inter.mp (Finset.mem_filter.mp hbad).1).1)
  have hu : Hits h i (e.1 0) := (mem_mask 0 i e).mp ((Finset.mem_union.mp hs).resolve_right ho)
  have hv : ¬ Hits h j (e.1 0) := fun h' => ho ((mem_mask 0 j e).mpr h')
  have hd := exclusive_distance hn hh i j ha t (e.1 0) ht hti hu hv k (by omega)
  exact heq.elim hd.1 hd.2

def lossRate (N d : ℕ) : ℝ := Real.log (64*(N:ℝ)/9) / d

theorem slow_layer (β : ℝ) (S R : Finset (Link L)) (x : Ω)
    (hr : R ⊆ S) (z : LatticeSite L) (N d : ℕ) (hN : 0 < N) (hd : 0 < d)
    (D : ℕ → Finset (Link L)) (hin : D d ⊆ R) (hm : Monotone D)
    (hb : 9/64 < responseSum β S R x z N) :
    ∃ k < d, 9/64 < responseSum β S (D k) x z N ∧
      layerLoss β S (D (k+1)) (D k) x z N <
        lossRate N d * responseSum β S (D k) x z N := by
  by_contra! h
  apply hb.not_ge
  refine layers_bound β S R x hr z N d D hin hm (fun _ => lossRate N d) ?_ h
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, lossRate,
    mul_div_cancel₀ _ hp.ne', Real.exp_neg, Real.exp_log (by positivity)]
  apply le_of_eq
  field_simp

/-- A violating nested rectangle pair forces a slowly changing prediction on
one of the actual bands in any nonempty window, including placements across the periodic seam. -/
theorem nested_obstruction {n h : ℕ} [NeZero (n*h)] (β : ℝ) (hn : 8 ≤ n) (hh : 4 ≤ h)
    (i j : Fin n) (ha : ¬ Apart i j) (x : LatticeConfig 2 (n*h))
    (z : LatticeSite (n*h)) (m : ℕ) (ht : Hits h j (z 0)) (hti : ¬ Hits h i (z 0))
    (hm : h ≤ m) (hl : m < n*h) (hp : spreadPrice β m ≤ 1/25)
    (a d : ℕ) (hd : 0 < d) (had : a+d < h)
    (Y : C(LatticeConfig 2 (n*h),ℝ)) (f : C(SUN 2 × SUN 2,ℝ)) (hf : Simultaneous f) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let N := phaseCount β
    let D := fun k => timeBand S (z 0) (a+k)
    let p := pt z 0 m
    Supports (spatialRim 0 B A) Y → conditionalMean β S Y x = 0 →
    0 < signedPair β S (15/34) (nestedPair z m f) Y x →
    ∃ k < d, 9/64 < responseSum β S (D k) x p N ∧
      layerLoss β S (D (k+1)) (D k) x p N <
        lossRate N d * responseSum β S (D k) x p N := by
  intro A B S N D p hy hz hfail
  have hN : 0 < N := Nat.succ_pos _
  have hcount : 1600 * Real.pi * |β| ≤ (N:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  refine slow_layer β S (interiorOf A B) x Finset.sdiff_subset p N d hN hd D
    (((band_mono _ _) (show a+d ≤ h-1 by omega)).trans
      (band_inside hn (by omega) i j ha _ ht hti))
    (fun _ _ hle => band_mono _ _ (Nat.add_le_add_left hle a)) ?_
  exact lt_of_not_ge fun hb => hfail.not_ge
    (nested_sum β i j x z m ht (hh.trans hm) hl N hN hcount hp hb Y hy hz f hf)


theorem rate_eventually (β : ℕ → ℝ) (h : ℕ → ℕ) (hh : Tendsto h atTop atTop)
    (hr : Tendsto (fun k => |β k| / (h k:ℝ)) atTop (𝓝 0)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, lossRate (phaseCount (β k)) (h k/3) < ε := by
  have hc : Tendsto (fun k => (h k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hh
  filter_upwards [hh.eventually (eventually_ge_atTop 6),
    hc.eventually (eventually_ge_atTop (128/ε)),
    hr.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/(102400*Real.pi)))]
    with k h6 heh hβ
  have hh' : 0 < (h k:ℝ) := by exact_mod_cast (show 0 < h k by omega)
  have hd : 0 < ((h k/3 : ℕ):ℝ) := by exact_mod_cast (show 0 < h k/3 by omega)
  have hq : (h k:ℝ) ≤ 4*((h k/3 : ℕ):ℝ) := by
    exact_mod_cast (show h k ≤ 4*(h k/3) by omega)
  have hn : (0:ℝ) < (phaseCount (β k):ℝ) := by
    exact_mod_cast (show 0 < phaseCount (β k) from Nat.succ_pos _)
  have hu : (phaseCount (β k):ℝ) < 1600*Real.pi*|β k| + 2 := by
    rw [phaseCount, Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1600*Real.pi*|β k|)]
  have ht := Real.log_le_sub_one_of_pos (show 0 < 64*(phaseCount (β k):ℝ)/9 by positivity)
  rw [lossRate,div_lt_iff₀ hd]
  change 128/ε ≤ (h k:ℝ) at heh
  rw [div_le_iff₀ he] at heh
  change |β k| / (h k:ℝ) < ε/(102400*Real.pi) at hβ
  rw [div_lt_div_iff₀ hh' (by positivity)] at hβ
  linarith only [ht, hu, hn, heh, hβ, mul_le_mul_of_nonneg_left hq he.le]


/-- A sign violation at a sufficiently fine cutoff gives a large surviving
response with arbitrarily small relative drop inside the middle third.
The cutoff is chosen before the compatible volume, exterior and probes. -/
theorem physical_obstruction (β : ℕ → ℝ) (h : ℕ → ℕ) (hh : Tendsto h atTop atTop)
    (hr : Tendsto (fun k => |β k| / (h k:ℝ)) atTop (𝓝 0)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (n : ℕ) [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (z : LatticeSite (n*h k)) (m : ℕ),
      8 ≤ n → ¬ Apart i j → Hits (h k) j (z 0) → ¬ Hits (h k) i (z 0) →
      h k ≤ m → m < n*h k →
      ∀ (Y : C(LatticeConfig 2 (n*h k),ℝ)) (f : C(SUN 2 × SUN 2,ℝ)), Simultaneous f →
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let S := A ∪ B
      let N := phaseCount (β k)
      let D := timeBand S (z 0)
      let p := pt z 0 m
      Supports (spatialRim 0 B A) Y → conditionalMean (β k) S Y x = 0 →
      0 < signedPair (β k) S (15/34) (nestedPair z m f) Y x →
      ∃ l, h k/3 ≤ l ∧ l < 2*(h k/3) ∧ 9/64 < responseSum (β k) S (D l) x p N ∧
        layerLoss (β k) S (D (l+1)) (D l) x p N <
          ε * responseSum (β k) S (D l) x p N := by
  filter_upwards [hh.eventually (eventually_ge_atTop 4),
    price_eventually β h hr (1/5) (by norm_num),rate_eventually β h hh hr ε he] with k hk hb he'
  intro n _ i j x z m hn ha ht hti hm hl Y f hf A B S N D p hy hz hfail
  have hp : spreadPrice (β k) m ≤ 1/25 := by
    have h₀ : (0:ℝ) < h k := by exact_mod_cast (by omega : 0 < h k)
    have hle : spreadPrice (β k) m ≤ spreadPrice (β k) (h k) :=
      div_le_div_of_nonneg_left (by positivity) h₀ (by exact_mod_cast hm)
    exact hle.trans (hb.trans (by norm_num))
  obtain ⟨r,hr',hbig,hslow⟩ := nested_obstruction (β k) hn hk i j ha x z m ht hti hm hl hp
    (h k/3) (h k/3) (by omega) (by omega) Y f hf hy hz hfail
  refine ⟨h k/3+r, by omega, by omega, hbig, ?_⟩
  rw [Nat.add_assoc]
  exact hslow.trans (mul_lt_mul_of_pos_right he' (lt_trans (by norm_num) hbig))

end R35.Twist
