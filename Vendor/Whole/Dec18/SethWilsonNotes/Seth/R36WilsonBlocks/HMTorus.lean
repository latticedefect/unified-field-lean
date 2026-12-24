import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.HMVariance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.HMForget
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.HMLoop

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

/-- Full, ordered and untraced straight spatial holonomies on one slice. -/
abbrev Windings (L : ℕ) := WindingIndex L → SUN 2

def bundleAt (t : ZMod L) : C(Ω, Windings L) :=
  ⟨fun u i => circuit t i u, continuous_pi fun i => (circuit t i).continuous⟩

def whole (t : ZMod L) : Finset (Link L) := Finset.univ.biUnion (tracks t)

theorem whole_spatial (t : ZMod L) (e : Link L) (he : e ∈ whole t) :
    e.1 0 = t ∧ e.2 ≠ 0 := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  exact tracks_spatial t i e hi

theorem track_whole (t : ZMod L) (i : WindingIndex L) : tracks t i ⊆ whole t :=
  fun _ he => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩

theorem bundle_average (t : ZMod L) (f : C(Windings L, ℝ)) (x : Ω) :
    refresh (whole t) (f.comp (bundleAt t)) x = ∫ u, f (bundleAt t u) ∂H := by
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  apply congrArg f
  funext i
  exact circuit_support t i _ _ fun e he => if_pos (track_whole t i he)

private def replaceAt (w : Windings L) (i : WindingIndex L) : C(SUN 2, Windings L) :=
  ⟨fun g j => if j = i then g else w j, by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · simp only [if_pos h]
      exact continuous_id
    · simp only [if_neg h]
      exact continuous_const⟩

omit [NeZero L] in
private theorem replaceAt_eq (t : ZMod L) (i : WindingIndex L) (e : Link L)
    (he : e ∈ tracks t i) (x u : Ω) :
    bundleAt t (splice {e} x u) =
      replaceAt (bundleAt t x) i (circuit t i (splice {e} x u)) := by
  funext j
  change circuit t j (splice {e} x u) =
    if j = i then circuit t i (splice {e} x u) else circuit t j x
  split_ifs with h
  · rw [h]
  apply circuit_support
  intro a ha
  have hne : a ≠ e := fun heq => h (tracks_unique t j i e (heq ▸ ha) he)
  exact if_neg (fun hm => hne (Finset.mem_singleton.mp hm))

/-- For arbitrary nonlinear dependence on all windings, the position of
the selected link within the line is irrelevant after Haar refresh. -/
theorem bundle_square (t : ZMod L) (f : C(Windings L, ℝ)) (Y : C(Ω, ℝ))
    (hy : Supports (whole t)ᶜ Y) (c : ℝ) (i : WindingIndex L) :
    let F := c • f.comp (bundleAt t) - Y
    ∀ e ∈ tracks t i, refresh {e} (F*F) = refresh (tracks t i) (F*F) := by
  intro F
  have hh (x : Ω) (e : Link L) (he : e ∈ tracks t i) :
      refresh {e} (F*F) x =
        ∫ g, (c * f (replaceAt (bundleAt t x) i g) - Y x)^2 ∂(sunHaar 2) := by
    let G : C(SUN 2, ℝ) :=
      ⟨fun g => (c * f (replaceAt (bundleAt t x) i g) - Y x)^2,
        ((continuous_const.mul (f.continuous.comp (replaceAt _ _).continuous)).sub
          continuous_const).pow 2⟩
    have hfix : Supports ({e} : Finset (Link L))ᶜ Y := by
      intro v w h
      refine hy v w fun a ha => h a (Finset.mem_compl.mpr ?_)
      intro hm
      exact Finset.mem_compl.mp ha ((Finset.mem_singleton.mp hm).symm ▸ track_whole t i he)
    refine Eq.trans ?_ (circuit_haar t i e he G x)
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    change (c * f (bundleAt t (splice {e} x u)) - Y (splice {e} x u)) *
      (c * f (bundleAt t (splice {e} x u)) - Y (splice {e} x u)) =
      (c * f (replaceAt (bundleAt t x) i (circuit t i (splice {e} x u))) - Y x)^2
    rw [replaceAt_eq t i e he, unchanged hfix, sq]
  intro e he
  symm
  refine same_haar _ _ _ ⟨e,he⟩ ?_
  intro a ha
  ext x
  exact (hh x a ha).trans (hh x e he).symm

theorem winding_count (L : ℕ) [NeZero L] :
    (Finset.univ : Finset (WindingIndex L)).card = 3 * L^2 := by
  simp [WindingIndex, Fintype.card_prod, ZMod.card, pow_two]

theorem miss_budget (β : ℝ) (L : ℕ) :
    1 - retained β L ^ (3*L^2) ≤ 3 * (L:ℝ)^2 * leftOver β ^ L := by
  have hu := pow_le_one₀ (leftOver_bounds β).1 (leftOver_bounds β).2.le (n := L)
  have hb := one_add_mul_le_pow (show -2 ≤ -(leftOver β ^ L) by linarith) (3*L^2)
  push_cast at hb
  unfold retained
  rw [sub_eq_add_neg (1:ℝ) (leftOver β ^ L)]
  linarith only [hb]

/-- Only the opposite probe has to be centered. No symmetry or
factorization hypothesis on the joint winding function is needed. -/
theorem winding_signed (β : ℝ) (S : Finset (Link L)) (x : Ω) (t : ZMod L)
    (hs : whole t ⊆ S) (f : C(Windings L, ℝ)) (Y : C(Ω, ℝ))
    (hy : Supports (whole t)ᶜ Y) (hz : conditionalMean β S Y x = 0)
    (c : ℝ) (hc : 0 < c) (hb : 3 * (L:ℝ)^2 * leftOver β ^ L ≤ c^2) :
    signedPair β S c (f.comp (bundleAt t)) Y x ≤ 0 := by
  refine haar_variance β S (whole t) x _ Y (retained β L ^ (3*L^2)) c _
    (pow_nonneg (retained_nonneg β L) _) hc ((miss_budget β L).trans hb)
    (bundle_average t f) hy hz ?_
  rw [← winding_count L]
  exact family_lower β S x L (tracks t) Finset.univ (fun i _ => (track_whole t i).trans hs)
    (fun i _ => tracks_card t i) (fun i _ => tracks_separated t i)
    ((c • f.comp (bundleAt t) - Y)*(c • f.comp (bundleAt t) - Y))
    (fun _ => mul_self_nonneg _) (fun i _ => bundle_square t f Y hy c i)


theorem block_winding {n h : ℕ} [NeZero (n*h)] (β : ℝ) (i j : Fin n)
    (x : LatticeConfig 2 (n*h)) (t : ZMod (n*h)) (ht : Hits h j t)
    (f : C(Windings (n*h), ℝ)) (Y : C(LatticeConfig 2 (n*h), ℝ))
    (hy : Supports (spatialRim 0 (mask (h:=h) 0 j) (mask (h:=h) 0 i)) Y)
    (hz : conditionalMean β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) Y x = 0)
    (c : ℝ) (hc : 0 < c)
    (hb : 3 * ((n*h:ℕ):ℝ)^2 * leftOver β ^ (n*h) ≤ c^2) :
    signedPair β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) c (f.comp (bundleAt t)) Y x ≤ 0 := by
  have hB : whole t ⊆ mask (h:=h) 0 j := by
    intro e he
    rw [mem_mask, (whole_spatial t e he).1]
    exact ht
  refine winding_signed β _ x t (fun e he => Finset.mem_union_right _ (hB he)) f Y ?_ hz c hc hb
  intro u v hv
  refine hy u v fun e he => hv e (Finset.mem_compl.mpr ?_)
  intro hw
  exact Finset.mem_compl.mp (rim_out _ _ (Finset.mem_inter.mp
    (Finset.mem_filter.mp he).1).1) (hB hw)

theorem winding_budget (β c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 3 * (N:ℝ)^2 * leftOver β ^ N ≤ c^2 := by
  filter_upwards [eventual_cost (leftOver_bounds β).1 (leftOver_bounds β).2
    (show 0 < c^2 / 3 by positivity)] with N hN
  linarith only [hN]

/-- Every placement, arbitrary joint probe on a spatial winding slice,
and any opposite spatial rim probe centered on the same pinned fiber.
Volume is taken separately at each cutoff. -/
theorem volume_winding (β : ℕ → ℝ) (n : ℕ → ℕ → ℕ) (h : ℕ → ℕ)
    [∀ k v, NeZero (n k v * h k)] (hh : ∀ k, 2 ≤ h k)
    (hn : ∀ k, Tendsto (n k) atTop atTop) (c : ℝ) (hc : 0 < c) :
    ∀ k, ∀ᶠ v in atTop, ∀ i j : Fin (n k v), ∀ x : LatticeConfig 2 (n k v * h k),
      ∀ t : ZMod (n k v * h k), Hits (h k) j t →
      ∀ (f : C(Windings (n k v * h k), ℝ)) (Y : C(LatticeConfig 2 (n k v * h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      Supports (spatialRim 0 B A) Y → conditionalMean (β k) (A ∪ B) Y x = 0 →
      signedPair (β k) (A ∪ B) c (f.comp (bundleAt t)) Y x ≤ 0 := by
  intro k
  obtain ⟨M, hM⟩ := eventually_atTop.1 (winding_budget (β k) c hc)
  filter_upwards [(hn k).eventually (eventually_ge_atTop M)] with v hv
  intro i j x t ht f Y A B hy hz
  exact block_winding (β k) i j x t ht f Y hy hz c hc
    (hM _ (hv.trans (Nat.le_mul_of_pos_right _ (by have := hh k; omega))))

/-- No residual counterexample can be approximated to the stated
quadratic tolerance by any of the joint winding probes, even with the
approximating function chosen separately for each exterior. -/
theorem winding_exclusion (β : ℕ → ℝ) (n : ℕ → ℕ → ℕ) (h : ℕ → ℕ)
    [∀ k v, NeZero (n k v * h k)] (hh : ∀ k, 2 ≤ h k)
    (hn : ∀ k, Tendsto (n k) atTop atTop) :
    ∀ k, ∀ᶠ v in atTop, ∀ i j : Fin (n k v), ∀ x : LatticeConfig 2 (n k v * h k),
      ∀ X Y : C(LatticeConfig 2 (n k v * h k), ℝ),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let E := total (β k) (A ∪ B) x
      Supports (spatialRim 0 B A) Y → conditionalMean (β k) (A ∪ B) Y x = 0 →
      0 < signedPair (β k) (A ∪ B) (15/34) X Y x →
      ∀ t : ZMod (n k v * h k), Hits (h k) j t → ∀ f : C(Windings (n k v * h k), ℝ),
      let W := f.comp (bundleAt t)
      E (X*X) < 6 * E ((X-W)*(X-W)) := by
  intro k
  filter_upwards [volume_winding β n h hh hn (1/100) (by norm_num) k] with v hv
  intro i j x X Y A B E hy hz hbad t ht f W
  exact lt_of_not_ge fun he => hbad.not_ge
    (sign_stable (β k) x (A ∪ B) X Y W (hv i j x t ht f Y hy hz) he)

end R35.Twist
