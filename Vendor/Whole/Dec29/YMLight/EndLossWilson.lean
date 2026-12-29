import Vendor.Whole.Dec29.YMLight.PatchEnds
import Vendor.Whole.Dec25.PatchGap.SlabSU2

/-!
# The slab losses of Wilson's SU(2) weight with both ends held, and the box up to `β = 2/5` (light layer)

Tom, 2026-12-29: "Wilson, ends held. Redo loss_space and loss_time with the last slice frozen, SU(2) up to β = 2/5".

PatchGap's `loss_space` (`18/100`) and `loss_time` (`1395/10000`) are proved for the slab with the first slice held (`slabW`). Their proofs use
the slab only through `ov (later n L) y`: which links are free, and that a free link reads its own value. Everything else (the field the other
cells put on a link, `staple`; the correlation bounds `cor_held`, `cor_one`, `cor_two`, `near_cor`; `patchLoss_of_poincare`) is about the
weight. Here they are redone for any set `J` of free links, then read at the middle links, the slab with both ends held.

* `wtJ ω J y`, `cellJ J p`: the slab with the links outside `J` held at `y`, and the free links of a cell.
* **`cell_fieldJ`**, **`others_fieldJ`**: the other cells give each free link of a cell a field of length at most `5β` (`others_field`).
* **`space_formJ`**, **`space_corJ`**, **`loss_spaceJ`**: a spatial cell with its four links free has the loss `18/100`.
* **`loss_timeJ`**: a time cell with both links free has the loss `1395/10000`. **`patchLoss_single`**, **`patchLoss_empty`**: a cell with
  one free link or none has any loss `≥ 0`.
* **`endLoss_wilson`**: **`EndLoss (wilson 2 β) L (1395/10000) (18/100)` for `0 ≤ β ≤ 2/5` and `L ≥ 3`.** With both ends held a spatial cell is
  wholly free or wholly frozen (its links share a slice), and a time cell keeps two, one or no free links.
* **`eventually_boxDefect_small_two_fifths`**: so by `eventually_defB_small_of_endLoss` (`2 · 0.1395 + 4 · 0.18 = 0.999 < 1`) the box defect of
  Wilson's SU(2) theory is at most `1/100` at every large side, for `β ≤ 2/5`. **`smallBox_two_fifths`**: **`SmallBox 2 β` for `0 ≤ β ≤ 2/5`.**
  The tree had the one box up to `β = 1/8` (`RH.SpectralWeight` influences) and the gap up to `2/5` (`uniformGap_two_fifths`); now the box
  reaches the gap's range.

**What it teaches.** The slab losses do not care which end is held. Freezing the last slice removes links from cells and never adds a
neighbour, so the losses computed for one held end hold for two. With the local forgetting, the slab-loss criterion gives the box and not only the
gap. For Wilson's weight that is the one-box criterion at `β = 2/5`, where the coefficient `a = I₂(β)/I₁(β) ≈ 0.098` lies past the crossover
`a = 1/16`. A weight of the Migdal–Kadanoff flow is not Wilson's, and its losses are not computed. `EndLoss` for the flow's weights near the
crossover is what is left of the box between influence `1/14` and `1/4`.

**What is not trivial and what is.** The `J` versions are PatchGap's proofs with `later` replaced by `J`; the case split of `endLoss_wilson` is
new and short. The box at `2/5` is the composition with `PatchEnds`, and through it with `PatchLocal`, the bridge and DoublingDefect's chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- an import makes the classical instances global; the slots are compared by the instance of `Fin` (as in `SlabSU2`)
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.YMLight

open MeasureTheory StatementsV3 Filter Topology Function Finset RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge RH.PatchGap
open YMCentre.Compactified (halfReTr)
open scoped InnerProductSpace Quaternion

/-! ## The slab with any set of free links -/

section general

variable {N n L : ℕ} [NeZero L]

/-- **The slab with the links outside `J` held at `y`.** -/
def wtJ (ω : PlaqWeight N) (J : Finset (Lk n L)) (y : Lk n L → SUN N) : Wt (SUN N) (Lk n L) where
  w := ⟨fun z => rho ω (ov J y z), (continuous_rho ω).comp (continuous_ov _ _)⟩
  pos _ := rho_pos ω _

theorem wtJ_apply (ω : PlaqWeight N) (J : Finset (Lk n L)) (y z : Lk n L → SUN N) :
    (wtJ ω J y).w z = ∏ p : Cl n L, ω.w (hl p (ov J y z)) := rfl

/-- The free links of a cell. -/
def cellJ (J : Finset (Lk n L)) (p : Cl n L) : Finset (Lk n L) := (lks p).filter fun i => i ∈ J

theorem mem_cellJ {J : Finset (Lk n L)} {p : Cl n L} {i : Lk n L} : i ∈ cellJ J p ↔ i ∈ lks p ∧ i ∈ J := mem_filter

theorem ovJ_free {J : Finset (Lk n L)} (y z : Lk n L → SUN N) {i : Lk n L} (hi : i ∈ J) : ov J y z i = z i := if_pos hi

/-- **A patch with no link has any loss.** -/
theorem patchLoss_empty {G I : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] [Fintype I] [DecidableEq I] (ρ : Wt G I) (δ : ℝ) :
    PatchLoss ν ρ ∅ δ := fun f => by simp

/-- **A patch of one link has any loss `≥ 0`.** -/
theorem patchLoss_single {G I : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] [Fintype I] [DecidableEq I] (ρ : Wt G I) (i : I)
    {δ : ℝ} (hδ : 0 ≤ δ) : PatchLoss ν ρ {i} δ := fun f => by
  rw [sum_singleton, sum_singleton]
  have : 0 ≤ ∫ z, (f - fl ν ρ i f) z ^ 2 * ρ.w z ∂pr ν I := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (ρ.pos z).le
  nlinarith

end general

/-! ## The field of the other cells, any free links -/

section field

variable {β : ℝ} (hβ : 0 ≤ β) {n L : ℕ} [NeZero L] {J : Finset (Lk n L)}

/-- A cell as a function of one of its free links. -/
theorem cell_fieldJ (hL : 2 ≤ L) (q : Cl n L) {i : Lk n L} (hi : i ∈ cellJ J q) (y z : Lk n L → SUN 2) : ∃ s : SUN 2,
    ∀ z' : Lk n L → SUN 2, (∀ j ∈ lks q, j ≠ i → z' j = z j) →
      (wilson 2 hβ).w (hl q (ov J y z')) = Real.exp (-β) * Real.exp (β * ⟪qu s, qu (z' i)⟫_ℝ) := by
  obtain ⟨s, h1, h2⟩ := staple (wilson 2 hβ) hL q (mem_cellJ.1 hi).1
  refine ⟨(s (ov J y z))⁻¹, fun z' hz => ?_⟩
  set x := ov J y z' with hx
  have hxi : x i = z' i := ovJ_free y z' (mem_cellJ.1 hi).2
  have h3 := h1 x (x i)
  rw [update_eq_self] at h3
  have h4 : s x = s (ov J y z) := h2 _ _ fun j hj hji => by
    rw [hx]; unfold ov; rw [hz j hj hji]
  rw [h3, h4, hxi, RH.SpectralWeight.wilson_w, real_inner_comm, inner_qu, inv_inv]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → Lk n L}

/-- **The other cells give each free link of a cell a field of length at most `5 β`**, any free links. -/
theorem others_fieldJ (hL : 3 ≤ L) (P : Cl n L) (he : Injective e) (hP : ∀ k, e k ∈ cellJ J P) (y z : Lk n L → SUN 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ H : ι → ℍ[ℝ], (∀ k, ‖H k‖ ≤ 5 * β) ∧ ∀ u : ι → SUN 2,
      ∏ q ∈ univ.erase P, (wilson 2 hβ).w (hl q (ov J y (extend e u z))) = C * Real.exp (∑ k, ⟪H k, qu (u k)⟫_ℝ) := by
  classical
  have one : ∀ q : Cl n L, q ≠ P → ∃ c : ℝ, 0 < c ∧ ∃ F : ι → ℍ[ℝ], (∀ k, ‖F k‖ ≤ if e k ∈ cellJ J q then β else 0) ∧
      ∀ u : ι → SUN 2, (wilson 2 hβ).w (hl q (ov J y (extend e u z))) = c * Real.exp (∑ k, ⟪F k, qu (u k)⟫_ℝ) := fun q hq => by
    have hmem : ∀ k, e k ∈ lks q → e k ∈ cellJ J q := fun k h => mem_cellJ.2 ⟨h, (mem_cellJ.1 (hP k)).2⟩
    by_cases h : ∃ k, e k ∈ cellJ J q
    · obtain ⟨k, hk⟩ := h
      have huniq : ∀ k', k' ≠ k → e k' ∉ lks q := fun k' hk' hm => hq
        (cell_unique hL (fun h => hk' (he h)) ⟨hm, (mem_cellJ.1 hk).1⟩ ⟨(mem_cellJ.1 (hP k')).1, (mem_cellJ.1 (hP k)).1⟩)
      obtain ⟨s, hs⟩ := cell_fieldJ hβ (by omega) q hk y z
      obtain ⟨F, Fk, Fo⟩ : ∃ F : ι → ℍ[ℝ], F k = β • qu s ∧ ∀ k', k' ≠ k → F k' = 0 :=
        ⟨fun k' => if k' = k then β • qu s else 0, if_pos rfl, fun k' h => if_neg h⟩
      refine ⟨Real.exp (-β), Real.exp_pos _, F, fun k' => ?_, fun u => ?_⟩
      · by_cases h : k' = k
        · rw [h, Fk, if_pos hk, norm_smul, norm_qu, mul_one, Real.norm_eq_abs, abs_of_nonneg hβ]
        · rw [Fo k' h, norm_zero]; split_ifs
          · exact hβ
          · exact le_rfl
      · rw [hs (extend e u z) fun j hj hji => ?_, he.extend_apply, sum_eq_single k (fun k' _ h => by rw [Fo k' h, inner_zero_left]) (by simp),
          Fk, real_inner_smul_left]
        refine extend_apply' _ _ _ ?_
        rintro ⟨k', rfl⟩
        exact huniq k' (fun h => hji (by rw [h])) hj
    · push Not at h
      refine ⟨(wilson 2 hβ).w (hl q (ov J y z)), (wilson 2 hβ).w_pos _, fun _ => 0, fun k => by rw [norm_zero, if_neg (h k)], fun u => ?_⟩
      have e1 : hl q (ov J y (extend e u z)) = hl q (ov J y z) := hl_congr q fun j hj => by
        have : extend e u z j = z j := extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; exact h k (hmem k hj))
        unfold ov; rw [this]
      rw [e1]; simp
  choose! c hc F hF hcF using one
  refine ⟨∏ q ∈ univ.erase P, c q, prod_pos fun q hq => hc q (mem_erase.1 hq).1, fun k => ∑ q ∈ univ.erase P, F q k, fun k => ?_, fun u => ?_⟩
  · have h1 : ∑ q ∈ univ.erase P, ‖F q k‖ ≤ ∑ q ∈ univ.erase P, (if e k ∈ cellJ J q then β else 0) :=
      sum_le_sum fun q hq => hF q (mem_erase.1 hq).1 k
    refine (norm_sum_le _ _).trans (h1.trans ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hβ
    have h2 : (univ.erase P).filter (fun q => e k ∈ cellJ J q) ⊆ (star (e k)).erase P := fun q hq => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hq
      exact mem_erase.2 ⟨(mem_erase.1 h3).1, mem_filter.2 ⟨mem_univ _, (mem_cellJ.1 h4).1⟩⟩
    have h3 := card_le_card h2
    rw [card_erase_of_mem (show P ∈ star (e k) from mem_filter.2 ⟨mem_univ _, (mem_cellJ.1 (hP k)).1⟩)] at h3
    have h4 := card_star_le (e k)
    exact_mod_cast (by omega : ((univ.erase P).filter fun q => e k ∈ cellJ J q).card ≤ 5)
  · rw [prod_congr rfl fun q hq => hcF q (mem_erase.1 hq).1 u, prod_mul_distrib, ← Real.exp_sum]
    congr 2
    rw [sum_comm]
    exact sum_congr rfl fun k _ => (sum_inner _ _ _).symm

end field

/-! ## The spatial cells, any free links -/

section space

variable {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) {n L : ℕ} [NeZero L] (hL : 3 ≤ L) {J : Finset (Lk n L)}

theorem sEdge_cellJ (c : Fin n × SliceSite L × Fin 3) (hc : ∀ k, sEdge c k ∈ J) (k : Fin 4) :
    sEdge c k ∈ cellJ J (Sum.inr c : Cl n L) :=
  mem_cellJ.2 ⟨mem_image_of_mem _ (mem_univ k), hc k⟩

include hL in
/-- **The slab as a function of the four links of a free spatial cell.** -/
theorem space_formJ (c : Fin n × SliceSite L × Fin 3) (hc : ∀ k, sEdge c k ∈ J) (y z : Lk n L → SUN 2) : ∃ C : ℝ, 0 < C ∧
    ∃ H : Fin 4 → ℍ[ℝ], (∀ k, ‖H k‖ ≤ 5 * β) ∧
    ∀ u : Fin 4 → SUN 2, (wtJ (wilson 2 hβ) J y).w (extend (sEdge c) u z) = C * w4 β H u := by
  have he := sEdge_injective (n := n) (by omega : 2 ≤ L) c
  obtain ⟨C, hC, H, hH, h⟩ := others_fieldJ hβ hL (Sum.inr c) he (sEdge_cellJ c hc) y z
  refine ⟨Real.exp (-β) * C, by positivity, H, hH, fun u => ?_⟩
  rw [wtJ_apply, ← mul_prod_erase univ _ (mem_univ (Sum.inr c)), h u]
  have ho : ∀ k, ov J y (extend (sEdge c) u z) (sEdge c k) = u k := fun k => by
    rw [ovJ_free y _ (hc k), he.extend_apply]
  have e1 : halfReTr (hl (Sum.inr c : Cl n L) (ov J y (extend (sEdge c) u z))) = Tq fun k => qu (u k) := by
    show halfReTr (ov J y _ (sEdge c 0) * ov J y _ (sEdge c 1) * (ov J y _ (sEdge c 2))⁻¹ * (ov J y _ (sEdge c 3))⁻¹) = _
    rw [ho, ho, ho, ho, ← qu_re, qu_mul, qu_mul, qu_mul, qu_inv, qu_inv]; rfl
  rw [RH.SpectralWeight.wilson_w, e1, w4, Real.exp_add]; ring

include hβ2 hL in
/-- **The correlations of the links of a free spatial cell.** -/
theorem space_corJ (c : Fin n × SliceSite L × Fin 3) (hc : ∀ k, sEdge c k ∈ J) (y : Lk n L → SUN 2) :
    (rd (sunHaar 2) (wtJ (wilson 2 hβ) J y) (sEdge c)).PairCor (1395 / 10000) (555 / 10000) (26 / 1000) := by
  have he := sEdge_injective (n := n) (by omega : 2 ≤ L) c
  set ρ := wtJ (wilson 2 hβ) J y with hρ
  intro A i j hij hi hj u hu v hv h0
  obtain ⟨l, m, hil, him, hjl, hjm, hlm, h⟩ := split_sets A i j hij hi hj
  have hH2 : ∀ {H : Fin 4 → ℍ[ℝ]}, (∀ k, ‖H k‖ ≤ 5 * β) → ∀ k, ‖H k‖ ≤ 2 := fun hH k => (hH k).trans (by linarith)
  rcases h with ⟨hA, hk⟩ | ⟨hA, hlA, hk⟩ | ⟨hA, hlA, hmA, hk⟩
  · rw [hA]
    refine pair_of_cor2 (sunHaar 2) ρ he hij hi hj (l := []) (fun k h1 h2 h3 => absurd (hk k h1) (by tauto)) (by simp) (κ := 1395 / 10000) (by norm_num)
      (fun z => ?_) hu hv h0
    obtain ⟨C, hC, H, hH, hf⟩ := space_formJ hβ hL c hc y z
    rw [← hρ] at hf
    have := (cor_held hβ hβ2 (hH2 hH) (fun k => z (sEdge c k)) hij hil him hjl hjm hlm).smul hC
    refine (show (fun p => avL (sunHaar 2) [] ρ.w (at2 (sEdge c i) (sEdge c j) z p)) = _ from funext fun p => ?_) ▸ this
    show ρ.w _ = _
    rw [at2_ext he, hf]; rfl
  · rw [hA]
    refine pair_of_cor2 (sunHaar 2) ρ he hij hi hj (l := [sEdge c l]) (fun k h1 h2 h3 => ?_) (fun s hs => ⟨l, hlA, hil.symm, hjl.symm, by simpa using hs⟩)
      (κ := 555 / 10000) (by norm_num) (fun z => ?_) hu hv h0
    · rcases hk k h1 with h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · rw [h]; exact List.mem_singleton.2 rfl
    obtain ⟨C, hC, H, hH, hf⟩ := space_formJ hβ hL c hc y z
    rw [← hρ] at hf
    have := (cor_one hβ hβ2 (hH2 hH) (fun k => z (sEdge c k)) hij hil him hjl hjm hlm).smul hC
    refine (show (fun p => avL (sunHaar 2) [sEdge c l] ρ.w (at2 (sEdge c i) (sEdge c j) z p)) = _ from funext fun p => ?_) ▸ this
    show ∫ g, ρ.w (update (at2 (sEdge c i) (sEdge c j) z p) (sEdge c l) g) ∂(sunHaar 2) = _
    simp only [at2_ext he, ← ext_update he, hf]
    rw [integral_const_mul]; rfl
  · rw [hA]
    refine pair_of_cor2 (sunHaar 2) ρ he hij hi hj (l := [sEdge c l, sEdge c m]) (fun k h1 h2 h3 => ?_) (fun s hs => ?_)
      (κ := 26 / 1000) (by norm_num) (fun z => ?_) hu hv h0
    · rcases hk k with h | h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · rw [h]; exact List.mem_cons_self
      · rw [h]; exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨l, hlA, hil.symm, hjl.symm, rfl⟩
      · exact ⟨m, hmA, him.symm, hjm.symm, by simpa using hs⟩
    obtain ⟨C, hC, H, hH, hf⟩ := space_formJ hβ hL c hc y z
    rw [← hρ] at hf
    have := (cor_two hβ hβ2 (hH2 hH) (fun k => z (sEdge c k)) hij hil him hjl hjm hlm).smul hC
    refine (show (fun p => avL (sunHaar 2) [sEdge c l, sEdge c m] ρ.w (at2 (sEdge c i) (sEdge c j) z p)) = _ from funext fun p => ?_) ▸ this
    show ∫ g, ∫ g', ρ.w (update (update (at2 (sEdge c i) (sEdge c j) z p) (sEdge c l) g) (sEdge c m) g') ∂(sunHaar 2) ∂(sunHaar 2) = _
    simp only [at2_ext he, ← ext_update he, hf]
    simp only [integral_const_mul]; rfl

include hβ2 hL in
/-- **The loss of a free spatial cell is at most `18/100`**, any free links. -/
theorem loss_spaceJ (c : Fin n × SliceSite L × Fin 3) (hc : ∀ k, sEdge c k ∈ J) (y : Lk n L → SUN 2) :
    PatchLoss (sunHaar 2) (wtJ (wilson 2 hβ) J y) (cellJ J (Sum.inr c : Cl n L)) (18 / 100) := by
  have he := sEdge_injective (n := n) (by omega : 2 ≤ L) c
  have hS : cellJ J (Sum.inr c : Cl n L) = univ.image (sEdge c) := by
    ext i
    refine ⟨fun h => (mem_cellJ.1 h).1, fun h => ?_⟩
    obtain ⟨k, -, rfl⟩ := mem_image.1 h
    exact sEdge_cellJ c hc k
  rw [hS]
  refine patchLoss_of_poincare (sunHaar 2) _ he (by norm_num) fun x => ?_
  have := Reads.four_links (space_corJ hβ hβ2 hL c hc y) x
  norm_num at this ⊢
  exact this

end space

/-! ## The time cells, any free links -/

section time

variable {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) {n L : ℕ} [NeZero L] (hL : 3 ≤ L) {J : Finset (Lk n L)}

include hL hβ2 in
/-- **The loss of a time cell with both links free is at most `1395/10000`**, any free links. -/
theorem loss_timeJ (c : Fin n × SliceSite L × Fin 3) (hup : upL c ∈ J) (hlo : loL c ∈ J) (y : Lk n L → SUN 2) :
    PatchLoss (sunHaar 2) (wtJ (wilson 2 hβ) J y) (cellJ J (Sum.inl c : Cl n L)) (1395 / 10000) := by
  have he := tEdge_injective c
  have hP : ∀ k, tEdge c k ∈ cellJ J (Sum.inl c : Cl n L) := fun k => by
    unfold tEdge
    split_ifs
    · exact mem_cellJ.2 ⟨by simp [lks], hup⟩
    · exact mem_cellJ.2 ⟨by simp [lks], hlo⟩
  have hS : cellJ J (Sum.inl c : Cl n L) = univ.image (tEdge c) := by
    ext i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := (mem_cellJ.1 h).1
      simp only [lks, mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact mem_image.2 ⟨0, mem_univ _, by simp [tEdge]⟩
      · exact mem_image.2 ⟨1, mem_univ _, by simp [tEdge]⟩
    · obtain ⟨k, -, rfl⟩ := mem_image.1 h; exact hP k
  rw [hS]
  set ρ := wtJ (wilson 2 hβ) J y with hρ
  have hform : ∀ z, Cor2 (sunHaar 2) (fun p => avL (sunHaar 2) [] ρ.w (at2 (tEdge c 0) (tEdge c 1) z p)) (1395 / 10000) := fun z => by
    obtain ⟨C, hC, H, hH, h⟩ := others_fieldJ hβ hL (Sum.inl c) he hP y z
    have key : ∀ p, avL (sunHaar 2) [] ρ.w (at2 (tEdge c 0) (tEdge c 1) z p) = Real.exp (-β) * C * twoW qu qu (H 0) (H 1) β p := fun p => by
      show ρ.w _ = _
      rw [at2_ext he]
      set u := update (update (fun k => z (tEdge c k)) 0 p.1) 1 p.2 with hu
      have u0 : u 0 = p.1 := by rw [hu, update_of_ne (by decide), update_self]
      have u1 : u 1 = p.2 := by rw [hu, update_self]
      rw [hρ, wtJ_apply, ← mul_prod_erase univ _ (mem_univ (Sum.inl c)), h u]
      have o0 : ov J y (extend (tEdge c) u z) (upL c) = p.1 := by
        rw [ovJ_free y _ hup, show upL c = tEdge c 0 by simp [tEdge], he.extend_apply, u0]
      have o1 : ov J y (extend (tEdge c) u z) (loL c) = p.2 := by
        rw [ovJ_free y _ hlo, show loL c = tEdge c 1 by simp [tEdge], he.extend_apply, u1]
      have e1 : hl (Sum.inl c : Cl n L) (ov J y (extend (tEdge c) u z)) = p.1 * p.2⁻¹ := by
        show ov J y _ (upL c) * (ov J y _ (loL c))⁻¹ = _; rw [o0, o1]
      rw [e1, RH.SpectralWeight.wilson_w, ← inner_qu, Fin.sum_univ_two, u0, u1, twoW, Real.exp_add (_ + _)]; ring
    have cR : Continuous fun p => avL (sunHaar 2) [] ρ.w (at2 (tEdge c 0) (tEdge c 1) z p) := ρ.w.continuous.comp (continuous_at2 _ _ z)
    refine near_cor spin_qu spin_qu (h := H 0) (k := H 1) (b := β) (θ := 0) (C := Real.exp (-β) * C) ((hH 0).trans (by linarith)) ((hH 1).trans (by linarith))
      hβ hβ2 cR (by positivity) le_rfl zero_lt_one (fun p => ?_) (fun p => (key p).le) ?_
    · rw [sub_zero, mul_one]; exact (key p).ge
    · have := kapp_mono hβ hβ2
      have h2 : kapp (2 / 5) ≤ 1395 / 10000 := by unfold kapp; norm_num
      linarith
  refine patchLoss_of_poincare (sunHaar 2) ρ he (by norm_num) fun x => ?_
  have h1 := Reads.two_angles (R := rd (sunHaar 2) ρ (tEdge c)) (A := ∅) (B := {0}) (C := {1}) (empty_subset _) (empty_subset _) (c := 1395 / 10000)
    (by norm_num) (fun u hu v hv h => pair_of_cor2 (sunHaar 2) ρ he (i := 0) (j := 1) (by decide) (notMem_empty _) (notMem_empty _) (l := [])
      (fun k _ h2 h3 => absurd (show k = 0 ∨ k = 1 by revert k; decide) (by tauto)) (by simp) (by norm_num) hform (by simpa using hu) (by simpa using hv) h) x
  have e0 : (univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (univ.erase (1 : Fin 2)) = {0} := by decide
  rw [Fin.sum_univ_two, e0, e1]
  linarith

end time

/-! ## Both ends held -/

/-- **The slab losses of Wilson's SU(2) weight with both ends held**: `1395/10000` for a time cell, `18/100` for a spatial one, `β ≤ 2/5`. -/
theorem endLoss_wilson {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    EndLoss (wilson 2 hβ) L (1395 / 10000) (18 / 100) := fun n U V p => by
  show PatchLoss (sunHaar 2) (wtJ (wilson 2 hβ) (middle n L) (ends n U V)) (cellJ (middle n L) p) (cellD (1395 / 10000) (18 / 100) p)
  rcases p with c | c
  · show PatchLoss (sunHaar 2) _ (cellJ (middle n L) (Sum.inl c : Cl n L)) (1395 / 10000)
    have hlks : lks (Sum.inl c : Cl n L) = {upL c, loL c} := rfl
    by_cases hu : upL c ∈ middle n L <;> by_cases hl : loL c ∈ middle n L
    · exact loss_timeJ hβ hβ2 hL c hu hl _
    · have : cellJ (middle n L) (Sum.inl c : Cl n L) = {upL c} := by
        ext i; simp only [mem_cellJ, hlks, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rfl
          · exact absurd h hl
        · rintro rfl; exact ⟨Or.inl rfl, hu⟩
      rw [this]; exact patchLoss_single _ _ _ (by norm_num)
    · have : cellJ (middle n L) (Sum.inl c : Cl n L) = {loL c} := by
        ext i; simp only [mem_cellJ, hlks, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · exact absurd h hu
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hl⟩
      rw [this]; exact patchLoss_single _ _ _ (by norm_num)
    · have : cellJ (middle n L) (Sum.inl c : Cl n L) = ∅ := by
        ext i; simp only [mem_cellJ, hlks, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro (rfl | rfl)
        · exact hu
        · exact hl
      rw [this]; exact patchLoss_empty _ _ _
  · show PatchLoss (sunHaar 2) _ (cellJ (middle n L) (Sum.inr c : Cl n L)) (18 / 100)
    by_cases hc : ∀ k, sEdge c k ∈ middle n L
    · exact loss_spaceJ hβ hβ2 hL c hc _
    · have hc' : ∀ k, sEdge c k ∉ middle n L := fun k hk => hc fun k' => by
        rw [mem_middle] at hk ⊢
        rwa [sEdge_time] at hk ⊢
      have : cellJ (middle n L) (Sum.inr c : Cl n L) = ∅ := by
        ext i
        simp only [mem_cellJ, notMem_empty, iff_false, not_and]
        intro h
        obtain ⟨k, -, rfl⟩ := mem_image.1 h
        exact hc' k
      rw [this]; exact patchLoss_empty _ _ _

/-- **The box defect of Wilson's SU(2) theory is at most `1/100` at every large side, for `β ≤ 2/5`.** -/
theorem eventually_boxDefect_small_two_fifths {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) :
    ∀ᶠ L in atTop, RH.OneBox.boxDefect 2 β L ≤ 1 / 100 := by
  have h := eventually_defB_small_of_endLoss (wilson 2 hβ) (by norm_num) (by norm_num) (by norm_num)
    fun L _ hL => endLoss_wilson hβ hβ2 L hL
  filter_upwards [h] with L hL
  rwa [RH.SameTable.defB_wilson] at hL

/-- **The one box at the gap's range: `SmallBox 2 β` for `0 ≤ β ≤ 2/5`.** -/
theorem smallBox_two_fifths {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) : RH.OneBox.SmallBox 2 β := by
  obtain ⟨L, hL, hL2⟩ := ((eventually_boxDefect_small_two_fifths hβ hβ2).and (eventually_ge_atTop 2)).exists
  exact ⟨L, hL2, hL.trans_lt (by norm_num)⟩

end RH.YMLight
