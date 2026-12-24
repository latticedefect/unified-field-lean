import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPLocal
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPFixed
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCPhysical

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

open Filter
open scoped Topology

/-- Only spatial rim observables and a deterministic exterior collar remain.
All expectations still sample every link in the union with the Wilson weight. -/
def SpatialTest (d : Fin 4) (β : ℝ) (A B : Finset (Link L)) (c : ℝ) : Prop :=
  ∀ (x : Ω) (U V : C(Ω, ℝ)), Supports (spatialRim d A B) U →
    Supports (spatialRim d B A) V → Quiet B U → Quiet A V →
    conditionalMean β (A ∪ B) U (onCollar (A ∪ B) x) = 0 →
    conditionalMean β (A ∪ B) V (onCollar (A ∪ B) x) = 0 →
    signedPair β (A ∪ B) c U V (onCollar (A ∪ B) x) ≤ 0

private theorem spatial_interior (d : Fin 4) (A B : Finset (Link L))
    {U : C(Ω, ℝ)} (h : Supports (spatialRim d A B) U) :
    Supports (rim A B ∩ (A ∪ B)) U :=
  fun x y he => h x y fun k hk => he k (Finset.mem_filter.mp hk).1

omit [NeZero L] in
private theorem inside {R S : Finset (Link L)} {U : C(Ω, ℝ)} (h : Supports (R ∩ S) U) :
    Supports S U := fun x y he => h x y fun k hk => he k (Finset.mem_inter.mp hk).2

theorem spatial_of_frozen (d : Fin 4) (β : ℝ) (A B : Finset (Link L)) {c : ℝ}
    (ht : Frozen β A B c) : SpatialTest d β A B c := by
  intro x U V hu hv qu qv hu0 hv0
  have hu' := spatial_interior d A B hu
  have hv' := spatial_interior d B A hv
  rw [Finset.union_comm B A] at hv'
  have huy := inside hu'
  have hvy := inside hv'
  have hs := ht x U V hu' hv' qu qv (by rw [collar_weight β _ _ huy, hu0, zero_mul])
    (by rw [collar_weight β _ _ hvy, hv0, zero_mul])
  rw [collar_deficit β _ _ _ _ huy hvy] at hs
  exact nonpos_of_mul_nonpos_left hs (pinned_mass_pos β _ x)

variable {n h : ℕ} [NeZero (n*h)]

theorem spatial_frozen (d : Fin 4) (β : ℝ) (i j : Fin n) (hh : 2 ≤ h) {c : ℝ}
    (ht : SpatialTest d β (mask (h:=h) d i) (mask (h:=h) d j) c) :
    Frozen β (mask (h:=h) d i) (mask (h:=h) d j) c := by
  intro x U V hu hv qu qv hu0 hv0
  have hU := spatial_support d i j hh U hu qu
  have hV := spatial_support d j i hh V (by rw [Finset.union_comm (mask (h:=h) d j)]; exact hv) qv
  have huy := inside hu
  have hvy := inside hv
  have hp := pinned_mass_pos β (mask (h:=h) d i ∪ mask (h:=h) d j) x
  rw [collar_weight β _ _ huy] at hu0
  rw [collar_weight β _ _ hvy] at hv0
  rw [collar_deficit β _ _ _ _ huy hvy]
  exact mul_nonpos_of_nonpos_of_nonneg (ht x U V hU hV qu qv
    ((mul_eq_zero.mp hu0).resolve_right hp.ne') ((mul_eq_zero.mp hv0).resolve_right hp.ne')) hp.le

theorem frozen_iff (d : Fin 4) (β : ℝ) (i j : Fin n) {c : ℝ} (hc : 0 ≤ c) :
    Frozen β (mask (h:=h) d i) (mask (h:=h) d j) c ↔
      RimTest d β (mask (h:=h) d i) (mask (h:=h) d j) c := by
  refine ⟨fun ht => (rim_iff_mean d β i j hc).mpr
    (quiet_test_mean d β i j hc (frozen_bound d β _ _ ht)), ?_⟩
  intro ht x U V hu hv _ _ hu0 hv0
  exact frozen_necessary d β _ _ hc ht x U V hu hv hu0 hv0

theorem spatial_iff (d : Fin 4) (β : ℝ) (i j : Fin n) (hh : 2 ≤ h) {c : ℝ} (hc : 0 ≤ c) :
    SpatialTest d β (mask (h:=h) d i) (mask (h:=h) d j) c ↔
      RimTest d β (mask (h:=h) d i) (mask (h:=h) d j) c :=
  Iff.trans ⟨spatial_frozen d β i j hh, spatial_of_frozen d β _ _⟩ (frozen_iff d β i j hc)

def PinnedTest (d : Fin 4) (β : ℝ) (n h : ℕ) [NeZero (n*h)] (c : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ Apart i j →
    SpatialTest d β (mask (h:=h) d i) (mask (h:=h) d j) c

theorem pinned_iff (d : Fin 4) (β : ℝ) (hh : 2 ≤ h) {c : ℝ} (hc : 0 ≤ c) :
    PinnedTest d β n h c ↔ InterfaceTest d β n h c :=
  ⟨fun ht i j hi ha => (spatial_iff d β i j hh hc).mp (ht i j hi ha),
   fun ht i j hi ha => (spatial_iff d β i j hh hc).mpr (ht i j hi ha)⟩

/-- A counterexample on a single fiber rules out this sufficient criterion.
No invariance or lower bound on the probability of the fiber is required. -/
theorem pin_obstruction (d : Fin 4) (β : ℝ) (A B : Finset (Link L)) {c : ℝ}
    (hc : 0 ≤ c) (x : Ω) (U V : C(Ω, ℝ))
    (hu : Supports (rim A B ∩ (A ∪ B)) U) (hv : Supports (rim B A ∩ (A ∪ B)) V)
    (hu0 : refresh (A ∪ B) (U * mass β) x = 0)
    (hv0 : refresh (A ∪ B) (V * mass β) x = 0)
    (hx : 0 < deficit β (A ∪ B) c U V x) : ¬ RimTest d β A B c :=
  fun ht => hx.not_ge (frozen_necessary d β A B hc ht x U V hu hv hu0 hv0)

/-- Conditional physical-scale conclusion, with the volume limit taken first. -/
theorem pinned_stride (b : ℕ → ℝ) (r H : ℕ → ℕ) [∀ k, NeZero (H k)]
    {τ δ : ℝ} (hτ : 0 < τ) (hd : 0 < δ) (hh : ∀ k, 2 ≤ H k)
    (href : Tendsto (fun k => 2^(r k)*H k) atTop atTop)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      PinnedTest 0 (b k) (2^(r k)*(v+8)) (H k) (stepC (δ/4^(r k)))) :
    let a := fun k => τ / ((4 * (2^(r k)*H k) : ℕ) : ℝ)
    (∀ k, 0 < a k ∧ a k * ((4 * (2^(r k)*H k) : ℕ) : ℝ) = τ) ∧
    Tendsto a atTop (𝓝 0) ∧
    (∀ k, Tendsto (fun v : ℕ => a k * ((2^(r k)*(v+8)*H k : ℕ) : ℝ)) atTop atTop) ∧
    volumeFirst (fun k v => 2^(r k)*(v+8)*H k) b (fun k => 4*(2^(r k)*H k)) ≤
      1/2 + stepC δ ∧ 1/2 + stepC δ < 1 := by
  apply flexible_stride b r H hτ hd hh href
  filter_upwards [ht] with k hk
  filter_upwards [hk] with v hv
  exact (pinned_iff _ _ (hh k) (stepC_nonneg (by positivity : 0 ≤ δ/4^(r k)))).mp hv

end R35.Block
