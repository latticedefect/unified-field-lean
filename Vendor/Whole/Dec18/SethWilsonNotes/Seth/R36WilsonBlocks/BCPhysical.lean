import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCLift
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCRows

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Spokes Filter
open scoped RealInnerProductSpace Topology
namespace R35.Block

/-- Vectors in every member of the family are orthogonal to all centered rows. -/
def Joint {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ) (K : ℕ → Submodule ℝ (Space L)) : Prop :=
  ∀ y, (∀ i, y ∈ K i) → ∀ t : ZMod L, ∀ x : meanZero d β t, ⟪y, (x.val.val : Space L)⟫ = 0

theorem to_vac {n h : ℕ} [NeZero (n * h)] {d : Fin 4} {β c : ℝ}
    {K : ℕ → Submodule ℝ (Space (n * h))} (s : Strip K n c) (hj : Joint d β K) :
    ∀ t, VacuumOn d β (fun i : Fin n => K i.val) t := by
  intro t x y hy
  have hk (i : Fin n) : y ∈ K i.val := by
    let : CompleteSpace (K i.val) := IsClosed.completeSpace_coe (hs := s.closed i.val)
    rw [← (K i.val).orthogonal_orthogonal]
    intro z hz
    rw [real_inner_comm]
    exact kernel_orth (fun j : Fin n => K j.val) hy i hz
  refine hj y ?_ t x
  intro i
  have hn : 0 < n := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (n * h)))
  have hp : Function.Periodic K n := s.periodic
  rw [← hp.map_mod_nat i]
  exact hk ⟨i % n, Nat.mod_lt i hn⟩

theorem slab_joint {n h : ℕ} [NeZero (n * h)] (d : Fin 4) (β : ℝ)
    (hn : 8 ≤ n) (hh : 2 ≤ h) : Joint d β (slab (L := n * h) d β h) := by
  intro y hy t x
  apply wilson_vacuum d β hn hh t x y
  change generator (exterior (n := n) (h := h) d β) y = 0
  simp only [generator, sum_apply]
  refine Finset.sum_eq_zero fun i _ => loss_zero _ i ?_
  rw [← slab_fin d β i]
  exact hy i.val


theorem joint_squeeze {L : ℕ} [NeZero L] {d : Fin 4} {β : ℝ}
    {K : ℕ → Submodule ℝ (Space L)} (hj : Joint d β K) : Joint d β (squeeze K) := by
  intro y hy
  apply hj y
  intro i
  have he := hy (i / 2)
  rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with hi | hi
  · exact hi.symm ▸ he.1.1
  · exact hi.symm ▸ he.1.2

/-- The initial correlations are allowed to approach 1/2 with a deficit
of order 4⁻ᵏ. Each step improves the parameter by a factor of at least four.
Only inclusion of the new exteriors is needed. -/
theorem dyadic_family {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ) {h : ℕ} (hh : 2 ≤ h)
    (hj : Joint d β (slab (L := L) d β h)) (k : ℕ) {n : ℕ} {δ : ℝ}
    (hn : 8 ≤ n) (hd : 0 ≤ δ)
    (s : Strip (slab (L := L) d β h) (2^k*n) (stepC (δ/4^k))) :
    ∃ K : ℕ → Submodule ℝ (Space L), Strip K n (stepC δ) ∧
      (∀ i, slab (L := L) d β (2^k*h) i ≤ K i) ∧ Joint d β K := by
  induction k generalizing n δ with
  | zero =>
    simp only [pow_zero, one_mul, div_one] at s ⊢
    exact ⟨_, s, fun _ => le_rfl, hj⟩
  | succ k ih =>
    rw [show 2^(k+1)*n = 2^k*(2*n) by ring,
      show δ/(4:ℝ)^(k+1) = (δ/4)/4^k by rw [pow_succ]; field_simp] at s
    obtain ⟨K, hK, hinc, hv⟩ := ih (by omega : 8 ≤ 2*n) (by positivity : 0 ≤ δ/4) s
    refine ⟨squeeze K, ?_, ?_, joint_squeeze hv⟩
    · simpa only [show 4*(δ/4) = δ by ring] using hK.squeeze_step hn (by positivity)
    intro i
    have hwidth : 2 ≤ 2^k*h := hh.trans (Nat.le_mul_of_pos_left _ (by positivity))
    rw [show 2^(k+1)*h = 2*(2^k*h) by ring]
    exact (slab_sub d β hwidth i).trans (inf_le_inf (inf_le_inf (hinc _) (hinc _)) (hinc _))

private theorem strip_norm {L n h : ℕ} [NeZero L] (d : Fin 4) (β : ℝ)
    (he : L = n*h) (hn : 8 ≤ n) (hh : 2 ≤ h)
    {K : ℕ → Submodule ℝ (Space L)} {c : ℝ} (hc : 0 ≤ c) (hs : c < 1/2)
    (s : Strip K n c) (hinc : ∀ i, slab (L := L) d β h i ≤ K i) (hj : Joint d β K) :
    ‖rowTransfer d β (0 : ZMod L) ((4*h : ℕ) : ZMod L)‖ ≤ 1/2+c := by
  subst L
  refine family_norm d β (fun i : Fin n => K i.val) hn hh hc hs (fun _ => s.closed _)
    ?_ ?_ (fun i => hinc i.val) (to_vac s hj)
  · have next (i j : Fin n) (hij : i.val + 1 = j.val ∨ i.val + 1 = j.val + n) :
        Edge (K i.val) (K j.val) c := by
      have ha := s.adjacent i.val
      rcases hij with h1|h1
      · rw [h1] at ha; exact ha
      rw [h1, s.periodic] at ha
      exact ha
    intro i j hne ha
    unfold Apart at ha
    by_cases h1 : i.val+1 = j.val ∨ i.val+1 = j.val+n
    · exact next i j h1
    exact (next j i (by omega)).reverse hc (s.closed _) (s.closed _)
  · intro i j ha
    rcases ha with h1|h1
    · exact s.far _ _ h1.1 (by omega)
    exact (s.far _ _ h1.1 (by omega)).reverse (s.closed _)

/-- A microscopic Wilson test at spacing h implies uniform row contraction
at spacing 4·2ᵏh. No assumption on a coarse operator is needed. -/
theorem dyadic_norm {n h : ℕ} (k : ℕ) [NeZero (2^k*n*h)] (d : Fin 4) (β : ℝ)
    (hn : 8 ≤ n) (hh : 2 ≤ h) {δ : ℝ} (hd : 0 < δ)
    (ht : InterfaceTest d β (2^k*n) h (stepC (δ/4^k))) :
    ‖rowTransfer d β (0 : ZMod (2^k*n*h)) ((4*(2^k*h) : ℕ) : ZMod (2^k*n*h))‖ ≤
      1/2 + stepC δ := by
  have hn' : 8 ≤ 2^k*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have s := slab_strip d β hn' hh (stepC_nonneg (by positivity : 0 ≤ δ/4^k)) ht
  obtain ⟨K,hK,hinc,hj⟩ := dyadic_family d β hh (slab_joint d β hn' hh) k hn hd.le s
  exact strip_norm d β (by ring : 2^k*n*h = n*(2^k*h)) hn
    (hh.trans (Nat.le_mul_of_pos_left _ (by positivity))) (stepC_nonneg hd.le)
    (stepC_lt hd) hK hinc hj

section Volume
variable {N : ℕ → ℕ → ℕ} [∀ k v, NeZero (N k v)] (b : ℕ → ℝ) (p : ℕ → ℕ)

/-- First pass to compatible larger volumes at the fixed cutoff.
The outer limsup then refines the cutoff. -/
private theorem dyadic_volume {c : ℝ}
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      rowNorm (N k v) (b k) (p k) ≤ c) :
    volumeFirst N b p ≤ c := by
  have hlo (k : ℕ) : 0 ≤ limsup (fun v => rowNorm (N k v) (b k) (p k)) atTop := by
    have hu (v) : 0 ≤ rowNorm (N k v) (b k) (p k) := norm_nonneg _
    have hb (v) : rowNorm (N k v) (b k) (p k) ≤ 1 := row_le_one _ _ _ _
    exact le_limsup_of_frequently_le (Eventually.of_forall hu).frequently
      ⟨1, eventually_map.mpr (Eventually.of_forall hb)⟩
  unfold volumeFirst
  apply limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.mpr (Eventually.of_forall hlo)⟩)
  filter_upwards [h] with k hk
  apply limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.mpr (Eventually.of_forall (fun v => norm_nonneg _))⟩)
  filter_upwards [hk] with v hv
  exact hv


end Volume

/-- Fix a separation τ and take the volume limsup before the cutoff limsup.
The hypothesis is at constant lattice stride two (three layers), with a
possibly vanishing microscopic deficit. -/
theorem dyadic_stride (b : ℕ → ℝ) {τ δ : ℝ} (hτ : 0 < τ) (hd : 0 < δ)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      InterfaceTest 0 (b k) (2^k*(v+8)) 2 (stepC (δ/4^k))) :
    let a := fun k : ℕ => τ / ((4 * (2^k*2) : ℕ) : ℝ)
    (∀ k, 0 < a k ∧ a k * ((4 * (2^k*2) : ℕ) : ℝ) = τ) ∧
    Tendsto a atTop (𝓝 0) ∧
    (∀ k : ℕ, Tendsto (fun v : ℕ => 2^k*(v+8)*2) atTop atTop) ∧
    volumeFirst (fun k v => 2^k*(v+8)*2) b (fun k => 4*(2^k*2)) ≤ 1/2 + stepC δ ∧
    1/2 + stepC δ < 1 := by
  refine ⟨fun k => ⟨by positivity, div_mul_cancel₀ _ (by positivity)⟩, ?_, ?_, ?_,
    by linarith only [stepC_lt hd]⟩
  · have hu : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    have ht' : Tendsto (fun k : ℕ => 4 * (2^k*2) : ℕ → ℕ) atTop atTop :=
      tendsto_atTop_mono (fun k => by omega) hu
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht')
  · intro k
    refine tendsto_atTop_mono (fun v => ?_) tendsto_id
    have hv := Nat.le_mul_of_pos_left (v+8) (by positivity : 0 < (2:ℕ)^k)
    dsimp
    omega
  · apply dyadic_volume
    filter_upwards [ht] with k hk
    filter_upwards [hk] with v hv
    exact dyadic_norm k 0 (b k) (by omega) (by decide) hd hv

/-- The scale gap can shrink like 4⁻ʳ. The initial stride and number
of doublings can both vary with the cutoff. The physical separation is
exactly τ and the physical volume grows before the lattice is refined. -/
theorem flexible_stride (b : ℕ → ℝ) (r H : ℕ → ℕ) [∀ k, NeZero (H k)]
    {τ δ : ℝ} (hτ : 0 < τ) (hd : 0 < δ) (hh : ∀ k, 2 ≤ H k)
    (href : Tendsto (fun k => 2^(r k)*H k) atTop atTop)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      InterfaceTest 0 (b k) (2^(r k)*(v+8)) (H k) (stepC (δ/4^(r k)))) :
    let a := fun k => τ / ((4 * (2^(r k)*H k) : ℕ) : ℝ)
    (∀ k, 0 < a k ∧ a k * ((4 * (2^(r k)*H k) : ℕ) : ℝ) = τ) ∧
    Tendsto a atTop (𝓝 0) ∧
    (∀ k, Tendsto (fun v : ℕ => a k * ((2^(r k)*(v+8)*H k : ℕ) : ℝ)) atTop atTop) ∧
    volumeFirst (fun k v => 2^(r k)*(v+8)*H k) b (fun k => 4*(2^(r k)*H k)) ≤
      1/2 + stepC δ ∧ 1/2 + stepC δ < 1 := by
  intro a
  have ha (k : ℕ) : 0 < a k := by
    have hk : 0 < H k := by have := hh k; omega
    unfold a
    positivity
  have hne (k : ℕ) : ((4 * (2^(r k)*H k) : ℕ) : ℝ) ≠ 0 := by
    have hk : 0 < H k := by have := hh k; omega
    positivity
  refine ⟨fun k => ⟨ha k, div_mul_cancel₀ _ (hne k)⟩, ?_, ?_, ?_,
    by linarith only [stepC_lt hd]⟩
  · have hu : Tendsto (fun k => 4 * (2^(r k)*H k)) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ (by decide)) href
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hu)
  · intro k
    have hv : Tendsto (fun v : ℕ => 2^(r k)*(v+8)*H k) atTop atTop := by
      refine tendsto_atTop_mono (fun v => ?_) tendsto_id
      have hk : 0 < H k := by have := hh k; omega
      exact (Nat.le_add_right v 8).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
        (Nat.le_mul_of_pos_right _ hk))
    exact (tendsto_natCast_atTop_atTop.comp hv).const_mul_atTop (ha k)
  · apply dyadic_volume
    filter_upwards [ht] with k hk
    filter_upwards [hk] with v hv
    exact dyadic_norm (r k) 0 (b k) (by omega) (hh k) hd hv

theorem initial_deficit (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    stepC (δ / 4^k) = 1/2 - δ/(2*(4^k+δ)) := by
  unfold stepC
  field_simp
  ring

theorem final_deficit {δ : ℝ} (hd : 0 < δ) :
    1/2 + stepC δ = 1 - δ/(2*(1+δ)) := by
  unfold stepC
  field_simp
  ring

end R35.Block
