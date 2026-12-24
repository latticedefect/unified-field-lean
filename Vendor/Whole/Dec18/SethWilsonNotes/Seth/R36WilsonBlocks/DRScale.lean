import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRCompare

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L

/-- The three remaining sides of the spatial rectangle after its first
direction-1 segment, in traversal order. -/
def backPath (z : LatticeSite L) (t m k : ℕ) : C(Ω, SUN 2) :=
  ⟨fun u => tran u (pt z t m) k * (horizontal u (tp z k) t m)⁻¹ *
      (tran u (pt z t 0) k)⁻¹, by
    have ht (w : LatticeSite L) (s : ℕ) : Continuous (fun u : Ω => tran u w s) := by
      induction s with
      | zero => exact continuous_const
      | succ s ih => exact ih.mul ((continuous_apply _).comp (continuous_apply _))
    exact ((ht (pt z t m) k).mul (prefix_cont (tp z k) t m).inv).mul
      (ht (pt z t 0) k).inv⟩

theorem backPath_fixed (z : LatticeSite L) (t m k : ℕ) (hk : 0 < k) (hk' : k < L)
    (u v : Ω) (h : ∀ e : Link L, e ∉ runLinks z t m → u e.1 e.2 = v e.1 e.2) :
    backPath z t m k u = backPath z t m k v := by
  have ht (w : LatticeSite L) (s : ℕ) : tran u w s = tran v w s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      have hu : u (tp w s) 2 = v (tp w s) 2 := by
        apply h (tp w s, 2)
        intro he
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
        exact (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.snd hj)
      rw [tran, tran, ih, hu]
  have hp : horizontal u (tp z k) t m = horizontal v (tp z k) t m := by
    apply prefix_eq
    intro i _
    apply h (pt (tp z k) t i, 1)
    intro he
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    have hx : pt z t j 2 = pt (tp z k) t i 2 := congrArg (fun e : Link L => e.1 2) hj
    simp only [pt, tp, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (2:Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2:Fin 4) ≠ 1), add_zero] at hx
    have hz : (k : ZMod L) = 0 := add_left_cancel (hx.symm.trans (add_zero _).symm)
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt hk', ZMod.val_zero] at hv
    exact hk.ne' hv
  simp only [backPath, ContinuousMap.coe_mk, ht, hp]


def rectangle (z : LatticeSite L) (t m k : ℕ) : C(Ω, SUN 2) :=
  transport z t m (backPath z t m k)

/-- Any spatial rectangle in the selected plane with a sufficiently long
free side. The width need not grow at all. -/
theorem rectangle_signed {n h : ℕ} [NeZero (n*h)] (β : ℝ) (i j : Fin n)
    (x : LatticeConfig 2 (n*h)) (z : LatticeSite (n*h))
    (t m d : ℕ) (ht : Hits h j (z 0 + (t : ZMod (n*h)))) (hm : 4 ≤ m) (hl : m ≤ n*h)
    (hd : 0 < d) (hd' : d < n*h)
    (f : C(SUN 2, ℝ)) (Y : C(LatticeConfig 2 (n*h), ℝ))
    (hy : Supports (spatialRim 0 (mask (h:=h) 0 j) (mask (h:=h) 0 i)) Y)
    (hz : conditionalMean β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) Y x = 0)
    (c : ℝ) (hc : 0 < c) (hb : spreadPrice β m ≤ c^2) :
    signedPair β (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) c
      (f.comp (rectangle z t m d)) Y x ≤ 0 := by
  have hs : runLinks z t m ⊆ mask (h:=h) 0 j := by
    intro e he
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp he
    rw [mem_mask]
    change Hits h j (pt z t r 0)
    simp only [pt, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0:Fin 4) ≠ 1), add_zero]
    exact ht
  refine run_signed β _ x z t m hm hl (fun e he => Finset.mem_union_right _ (hs he))
    _ (backPath_fixed z t m d hd hd') f Y ?_ hz c hc hb
  intro u v huv
  refine hy u v fun e he => huv e (Finset.mem_compl.mpr ?_)
  intro hw
  exact Finset.mem_compl.mp (rim_out _ _ (Finset.mem_inter.mp
    (Finset.mem_filter.mp he).1).1) (hs hw)

open scoped Topology

theorem price_eventually (β : ℕ → ℝ) (m : ℕ → ℕ)
    (ht : Tendsto (fun k => |β k| / (m k:ℝ)) atTop (𝓝 0)) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k in atTop, spreadPrice (β k) (m k) ≤ c^2 := by
  have h : Tendsto (fun k => spreadPrice (β k) (m k)) atTop (𝓝 0) := by
    simpa only [spreadPrice, mul_div_assoc, mul_zero] using ht.const_mul (32*Real.pi^2)
  exact (h.eventually (gt_mem_nhds (by positivity : (0:ℝ) < c^2))).mono fun _ hk => hk.le

/-- Uniform in volume once the box contains the specified side. This
assumes a cutoff schedule, not a construction of that schedule. -/
theorem physical_rectangles (β : ℕ → ℝ) (h : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ h k)
    (hr : Tendsto (fun k => |β k| / (h k:ℝ)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (z : LatticeSite (n*h k)) (t m d : ℕ),
      Hits (h k) j (z 0 + (t : ZMod (n*h k))) → h k ≤ m → m ≤ n*h k →
      0 < d → d < n*h k → ∀ (f : C(SUN 2, ℝ)) (Y : C(LatticeConfig 2 (n*h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      Supports (spatialRim 0 B A) Y → conditionalMean (β k) (A ∪ B) Y x = 0 →
      signedPair (β k) (A ∪ B) c (f.comp (rectangle z t m d)) Y x ≤ 0 := by
  filter_upwards [hh, price_eventually β h hr c hc] with k hk hb
  intro n _ i j x z t m d ht hm hl hd hd' f Y A B hy hz
  refine rectangle_signed (β k) i j x z t m d ht (hk.trans hm) hl hd hd' f Y hy hz c hc ?_
  apply le_trans _ hb
  have hp : (0:ℝ) < h k := by exact_mod_cast (by omega : 0 < h k)
  exact div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast hm)


/-- Exclude every approximation of a bad pair by a *single* rectangle
function within the indicated tolerance, even on a chosen exterior. -/
theorem rectangle_exclusion (β : ℕ → ℝ) (h : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ h k)
    (hr : Tendsto (fun k => |β k| / (h k:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n) (x : LatticeConfig 2 (n*h k))
      (X Y : C(LatticeConfig 2 (n*h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let E := fun F => conditionalMean (β k) (A ∪ B) F x
      Supports (spatialRim 0 B A) Y → E Y = 0 →
      15/34 * (E (X*X) + E (Y*Y)) < 2 * E (X*Y) →
      ∀ (z : LatticeSite (n*h k)) (t m d : ℕ),
      Hits (h k) j (z 0 + (t : ZMod (n*h k))) → h k ≤ m → m ≤ n*h k →
      0 < d → d < n*h k → ∀ f : C(SUN 2, ℝ),
      let W := f.comp (rectangle z t m d)
      E (X*X) < 6 * E ((X-W)*(X-W)) := by
  filter_upwards [physical_rectangles β h hh hr (1/100) (by norm_num)] with k hk
  intro n _ i j x X Y A B E hy hz hbad z t m d ht hm hl hd hd' f W
  have hw := hk n i j x z t m d ht hm hl hd hd' f Y hy hz
  have ha : total (β k) (A ∪ B) x (X*X) <
      6 * total (β k) (A ∪ B) x ((X-W)*(X-W)) :=
    lt_of_not_ge fun he => (sub_pos.mpr hbad).not_ge (sign_stable (β k) x (A ∪ B) X Y W hw he)
  rw [total_eq, total_eq, ← mul_assoc] at ha
  exact lt_of_mul_lt_mul_right ha (pinned_mass_pos _ _ _).le

end R35.Twist
