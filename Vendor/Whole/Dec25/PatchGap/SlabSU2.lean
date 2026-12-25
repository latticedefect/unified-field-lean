import Vendor.Whole.Dec25.PatchGap.PatchRatio
import Vendor.Whole.Dec25.PatchGap.PatchReads
import Vendor.Whole.Dec25.PatchGap.QuatPlaq

/-!
# The loss of a plaquette for Wilson's weight on `SU(2)`, and the gap up to `β = 2/5`

* `others_field`: the cells other than `P` give each link of `P` a field of length at most `5 β`, for sides `L ≥ 3`.
* **`loss_space`**: on the slab, with any slice `0`, a spatial plaquette has the loss `18/100`; **`loss_time`**: a time plaquette `1395/10000`.
* **`uniformGap_two_fifths`**: `2 · 0.1395 + 4 · 0.18 < 1`, so `UniformGap 2 β` for every `0 ≤ β ≤ 2/5`: the transfer operator of the 4D theory with
  Wilson's weight has a gap that does not depend on the volume.

The bound before this was `β ≤ 1/8` (`RH.SpectralWeight.uniformGap_two_eighth`), by the influences of single links.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- an import makes the classical instances global; the slots are compared by the instance of `Fin`
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.PatchGap

open MeasureTheory StatementsV3 Filter Topology Function Finset RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge
open YMCentre.Compactified (halfReTr)
open scoped InnerProductSpace Quaternion

/-! ## Overwriting the links of a patch -/

section overwrite

variable {ι I G : Type*} [DecidableEq ι] [DecidableEq I] {e : ι → I} (he : Injective e)

include he

theorem ext_update (u : ι → G) (z : I → G) (k : ι) (x : G) : extend e (update u k x) z = update (extend e u z) (e k) x := by
  funext s
  by_cases h : ∃ k', e k' = s
  · obtain ⟨k', rfl⟩ := h
    rw [he.extend_apply]
    by_cases hk : k' = k
    · subst hk; simp
    · rw [update_of_ne hk, update_of_ne fun h => hk (he h), he.extend_apply]
  · rw [extend_apply' _ _ _ h, update_of_ne fun h' => h ⟨k, h'.symm⟩, extend_apply' _ _ _ h]

theorem ext_self (z : I → G) : extend e (fun k => z (e k)) z = z := by
  funext s
  by_cases h : ∃ k', e k' = s
  · obtain ⟨k', rfl⟩ := h; rw [he.extend_apply]
  · rw [extend_apply' _ _ _ h]

theorem at2_ext (z : I → G) (i j : ι) (p : G × G) :
    at2 (e i) (e j) z p = extend e (update (update (fun k => z (e k)) i p.1) j p.2) z := by
  rw [ext_update he, ext_update he, ext_self he]; rfl

end overwrite

theorem Cor2.smul {G : Type*} [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G} {R : G × G → ℝ} {κ : ℝ} (h : Cor2 μ R κ) {C : ℝ}
    (hC : 0 < C) : Cor2 μ (fun p => C * R p) κ := by
  intro F K hF
  have e : ∀ f : G × G → ℝ, ∫ p, f p * (C * R p) ∂(μ.prod μ) = C * ∫ p, f p * R p ∂(μ.prod μ) := fun f => by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
  rw [e fun p => F p.1] at hF
  have h1 := h F K ((mul_eq_zero.1 hF).resolve_left hC.ne')
  rw [e fun p => F p.1 * K p.2, e fun p => F p.1 ^ 2, e fun p => K p.2 ^ 2, abs_mul, abs_of_pos hC, mul_mul_mul_comm,
    Real.sqrt_mul (mul_self_nonneg C), Real.sqrt_mul_self hC.le]
  calc _ ≤ C * (κ * Real.sqrt ((∫ p, F p.1 ^ 2 * R p ∂(μ.prod μ)) * ∫ p, K p.2 ^ 2 * R p ∂(μ.prod μ))) := mul_le_mul_of_nonneg_left h1 hC.le
    _ = _ := by ring

/-! ## The field of the other cells -/

section field

variable {β : ℝ} (hβ : 0 ≤ β) {n L : ℕ} [NeZero L]

theorem ov_free (y z : Lk n L → SUN 2) {i : Lk n L} (hi : i.1 ≠ 0) : ov (later n L) y z i = z i := if_pos (mem_later.2 hi)

/-- A cell as a function of one of its links. -/
theorem cell_field (hL : 2 ≤ L) (q : Cl n L) {i : Lk n L} (hi : i ∈ cellS q) (y z : Lk n L → SUN 2) : ∃ s : SUN 2, ∀ z' : Lk n L → SUN 2,
    (∀ j ∈ lks q, j ≠ i → z' j = z j) →
      (wilson 2 hβ).w (hl q (ov (later n L) y z')) = Real.exp (-β) * Real.exp (β * ⟪qu s, qu (z' i)⟫_ℝ) := by
  obtain ⟨s, h1, h2⟩ := staple (wilson 2 hβ) hL q (mem_cellS.1 hi).1
  refine ⟨(s (ov (later n L) y z))⁻¹, fun z' hz => ?_⟩
  set x := ov (later n L) y z' with hx
  have hxi : x i = z' i := ov_free y z' (mem_cellS.1 hi).2
  have h3 := h1 x (x i)
  rw [update_eq_self] at h3
  have h4 : s x = s (ov (later n L) y z) := h2 _ _ fun j hj hji => by
    rw [hx]; unfold ov; rw [hz j hj hji]
  rw [h3, h4, hxi, wilson_w, real_inner_comm, inner_qu, inv_inv]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → Lk n L}

/-- **The other cells give each link of a cell a field of length at most `5 β`.** -/
theorem others_field (hL : 3 ≤ L) (P : Cl n L) (he : Injective e) (hP : ∀ k, e k ∈ cellS P) (y z : Lk n L → SUN 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ H : ι → ℍ[ℝ], (∀ k, ‖H k‖ ≤ 5 * β) ∧ ∀ u : ι → SUN 2,
      ∏ q ∈ univ.erase P, (wilson 2 hβ).w (hl q (ov (later n L) y (extend e u z))) = C * Real.exp (∑ k, ⟪H k, qu (u k)⟫_ℝ) := by
  classical
  have one : ∀ q : Cl n L, q ≠ P → ∃ c : ℝ, 0 < c ∧ ∃ F : ι → ℍ[ℝ], (∀ k, ‖F k‖ ≤ if e k ∈ cellS q then β else 0) ∧ ∀ u : ι → SUN 2,
      (wilson 2 hβ).w (hl q (ov (later n L) y (extend e u z))) = c * Real.exp (∑ k, ⟪F k, qu (u k)⟫_ℝ) := fun q hq => by
    have hmem : ∀ k, e k ∈ lks q → e k ∈ cellS q := fun k h => mem_cellS.2 ⟨h, (mem_cellS.1 (hP k)).2⟩
    by_cases h : ∃ k, e k ∈ cellS q
    · obtain ⟨k, hk⟩ := h
      have huniq : ∀ k', k' ≠ k → e k' ∉ lks q := fun k' hk' hm => hq
        (cell_unique hL (fun h => hk' (he h)) ⟨hm, (mem_cellS.1 hk).1⟩ ⟨(mem_cellS.1 (hP k')).1, (mem_cellS.1 (hP k)).1⟩)
      obtain ⟨s, hs⟩ := cell_field hβ (by omega) q hk y z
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
      refine ⟨(wilson 2 hβ).w (hl q (ov (later n L) y z)), (wilson 2 hβ).w_pos _, fun _ => 0, fun k => by rw [norm_zero, if_neg (h k)], fun u => ?_⟩
      have e1 : hl q (ov (later n L) y (extend e u z)) = hl q (ov (later n L) y z) := hl_congr q fun j hj => by
        have : extend e u z j = z j := extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; exact h k (hmem k hj))
        unfold ov; rw [this]
      rw [e1]; simp
  choose! c hc F hF hcF using one
  refine ⟨∏ q ∈ univ.erase P, c q, prod_pos fun q hq => hc q (mem_erase.1 hq).1, fun k => ∑ q ∈ univ.erase P, F q k, fun k => ?_, fun u => ?_⟩
  · have h1 : ∑ q ∈ univ.erase P, ‖F q k‖ ≤ ∑ q ∈ univ.erase P, (if e k ∈ cellS q then β else 0) := sum_le_sum fun q hq => hF q (mem_erase.1 hq).1 k
    refine (norm_sum_le _ _).trans (h1.trans ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hβ
    have h2 : (univ.erase P).filter (fun q => e k ∈ cellS q) ⊆ (star (e k)).erase P := fun q hq => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hq
      exact mem_erase.2 ⟨(mem_erase.1 h3).1, mem_filter.2 ⟨mem_univ _, (mem_cellS.1 h4).1⟩⟩
    have h3 := card_le_card h2
    rw [card_erase_of_mem (show P ∈ star (e k) from mem_filter.2 ⟨mem_univ _, (mem_cellS.1 (hP k)).1⟩)] at h3
    have h4 := card_star_le (e k)
    exact_mod_cast (by omega : ((univ.erase P).filter fun q => e k ∈ cellS q).card ≤ 5)
  · rw [prod_congr rfl fun q hq => hcF q (mem_erase.1 hq).1 u, prod_mul_distrib, ← Real.exp_sum]
    congr 2
    rw [sum_comm]
    exact sum_congr rfl fun k _ => (sum_inner _ _ _).symm

end field

/-! ## The spatial plaquettes -/

section space

variable {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) {n L : ℕ} [NeZero L] (hL : 3 ≤ L)

theorem sEdge_cellS (c : Fin n × SliceSite L × Fin 3) (k : Fin 4) : sEdge c k ∈ cellS (Sum.inr c : Cl n L) :=
  mem_cellS.2 ⟨mem_image_of_mem _ (mem_univ k), by rw [sEdge_time]; exact Fin.succ_ne_zero _⟩

include hL in
/-- **The slab as a function of the four links of a spatial plaquette.** -/
theorem space_form (c : Fin n × SliceSite L × Fin 3) (y z : Lk n L → SUN 2) : ∃ C : ℝ, 0 < C ∧ ∃ H : Fin 4 → ℍ[ℝ], (∀ k, ‖H k‖ ≤ 5 * β) ∧
    ∀ u : Fin 4 → SUN 2, (slabW (wilson 2 hβ) y).w (extend (sEdge c) u z) = C * w4 β H u := by
  have he := sEdge_injective (n := n) (by omega : 2 ≤ L) c
  obtain ⟨C, hC, H, hH, h⟩ := others_field hβ hL (Sum.inr c) he (sEdge_cellS c) y z
  refine ⟨Real.exp (-β) * C, by positivity, H, hH, fun u => ?_⟩
  rw [slabW_apply, ← mul_prod_erase univ _ (mem_univ (Sum.inr c)), h u]
  have ho : ∀ k, ov (later n L) y (extend (sEdge c) u z) (sEdge c k) = u k := fun k => by
    rw [ov_free y _ (mem_cellS.1 (sEdge_cellS c k)).2, he.extend_apply]
  have e1 : halfReTr (hl (Sum.inr c : Cl n L) (ov (later n L) y (extend (sEdge c) u z))) = Tq fun k => qu (u k) := by
    show halfReTr (ov _ y _ (sEdge c 0) * ov _ y _ (sEdge c 1) * (ov _ y _ (sEdge c 2))⁻¹ * (ov _ y _ (sEdge c 3))⁻¹) = _
    rw [ho, ho, ho, ho, ← qu_re, qu_mul, qu_mul, qu_mul, qu_inv, qu_inv]; rfl
  rw [wilson_w, e1, w4, Real.exp_add]; ring

theorem rest : ∀ i j : Fin 4, i ≠ j → ∃ l m : Fin 4, i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m ∧ ∀ k, k = i ∨ k = j ∨ k = l ∨ k = m := by
  intro i j hij
  obtain ⟨l, m, hil, him, hjl, hjm, hlm, h, -⟩ := Reads.others i j hij
  refine ⟨l, m, hil, him, hjl, hjm, hlm, fun k => ?_⟩
  by_cases hk : k = i
  · exact Or.inl hk
  · have h1 : k ∈ univ.erase i := mem_erase.2 ⟨hk, mem_univ k⟩
    rw [h, mem_insert, mem_insert, mem_singleton] at h1
    tauto

theorem split_sets : ∀ (A : Finset (Fin 4)) (i j : Fin 4), i ≠ j → i ∉ A → j ∉ A → ∃ l m : Fin 4, i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m ∧
    ((A.card = 2 ∧ ∀ k, k ∉ A → k = i ∨ k = j) ∨ (A.card = 1 ∧ l ∉ A ∧ ∀ k, k ∉ A → k = i ∨ k = j ∨ k = l) ∨
      (A.card = 0 ∧ l ∉ A ∧ m ∉ A ∧ ∀ k, k = i ∨ k = j ∨ k = l ∨ k = m)) := by
  intro A i j hij hi hj
  obtain ⟨l, m, hil, him, hjl, hjm, hlm, hk⟩ := rest i j hij
  have hA : ∀ k, k ∈ A → k = l ∨ k = m := fun k h => by
    rcases hk k with rfl | rfl | h' | h'
    · exact absurd h hi
    · exact absurd h hj
    · exact Or.inl h'
    · exact Or.inr h'
  have one : ∀ a b : Fin 4, a ∈ A → b ∉ A → (∀ k, k ∈ A → k = a ∨ k = b) → A.card = 1 := fun a b ha hb h =>
    card_eq_one.2 ⟨a, eq_singleton_iff_unique_mem.2 ⟨ha, fun k hk' => (h k hk').resolve_right fun h' => hb (h' ▸ hk')⟩⟩
  by_cases hl : l ∈ A <;> by_cases hm : m ∈ A
  · refine ⟨l, m, hil, him, hjl, hjm, hlm, Or.inl ⟨?_, fun k h => ?_⟩⟩
    · have : A = {l, m} := by
        ext k
        rw [mem_insert, mem_singleton]
        exact ⟨hA k, fun h => by rcases h with rfl | rfl <;> assumption⟩
      rw [this, card_pair hlm]
    · rcases hk k with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd (h' ▸ hl) h
      · exact absurd (h' ▸ hm) h
  · refine ⟨m, l, him, hil, hjm, hjl, hlm.symm, Or.inr (Or.inl ⟨one l m hl hm hA, hm, fun k h => ?_⟩)⟩
    rcases hk k with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact absurd (h' ▸ hl) h
    · exact Or.inr (Or.inr h')
  · refine ⟨l, m, hil, him, hjl, hjm, hlm, Or.inr (Or.inl ⟨one m l hm hl fun k h => (hA k h).symm, hl, fun k h => ?_⟩)⟩
    rcases hk k with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
    · exact absurd (h' ▸ hm) h
  · refine ⟨l, m, hil, him, hjl, hjm, hlm, Or.inr (Or.inr ⟨card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun k h => ?_), hl, hm, hk⟩)⟩
    rcases hA k h with rfl | rfl
    · exact hl h
    · exact hm h

include hβ2 hL in
/-- **The correlations of the links of a spatial plaquette.** -/
theorem space_cor (c : Fin n × SliceSite L × Fin 3) (y : Lk n L → SUN 2) :
    (rd (sunHaar 2) (slabW (wilson 2 hβ) y) (sEdge c)).PairCor (1395 / 10000) (555 / 10000) (26 / 1000) := by
  have he := sEdge_injective (n := n) (by omega : 2 ≤ L) c
  set ρ := slabW (wilson 2 hβ) y with hρ
  intro A i j hij hi hj u hu v hv h0
  obtain ⟨l, m, hil, him, hjl, hjm, hlm, h⟩ := split_sets A i j hij hi hj
  have hH2 : ∀ {H : Fin 4 → ℍ[ℝ]}, (∀ k, ‖H k‖ ≤ 5 * β) → ∀ k, ‖H k‖ ≤ 2 := fun hH k => (hH k).trans (by linarith)
  rcases h with ⟨hA, hk⟩ | ⟨hA, hlA, hk⟩ | ⟨hA, hlA, hmA, hk⟩
  · rw [hA]
    refine pair_of_cor2 (sunHaar 2) ρ he hij hi hj (l := []) (fun k h1 h2 h3 => absurd (hk k h1) (by tauto)) (by simp) (κ := 1395 / 10000) (by norm_num)
      (fun z => ?_) hu hv h0
    obtain ⟨C, hC, H, hH, hf⟩ := space_form hβ hL c y z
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
    obtain ⟨C, hC, H, hH, hf⟩ := space_form hβ hL c y z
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
    obtain ⟨C, hC, H, hH, hf⟩ := space_form hβ hL c y z
    rw [← hρ] at hf
    have := (cor_two hβ hβ2 (hH2 hH) (fun k => z (sEdge c k)) hij hil him hjl hjm hlm).smul hC
    refine (show (fun p => avL (sunHaar 2) [sEdge c l, sEdge c m] ρ.w (at2 (sEdge c i) (sEdge c j) z p)) = _ from funext fun p => ?_) ▸ this
    show ∫ g, ∫ g', ρ.w (update (update (at2 (sEdge c i) (sEdge c j) z p) (sEdge c l) g) (sEdge c m) g') ∂(sunHaar 2) ∂(sunHaar 2) = _
    simp only [at2_ext he, ← ext_update he, hf]
    simp only [integral_const_mul]; rfl

include hβ2 hL in
/-- **The loss of a spatial plaquette is at most `18/100`.** -/
theorem loss_space (c : Fin n × SliceSite L × Fin 3) (y : Lk n L → SUN 2) :
    PatchLoss (sunHaar 2) (slabW (wilson 2 hβ) y) (cellS (Sum.inr c : Cl n L)) (18 / 100) := by
  have he := sEdge_injective (n := n) (by omega : 2 ≤ L) c
  have hS : cellS (Sum.inr c : Cl n L) = univ.image (sEdge c) := by
    ext i
    refine ⟨fun h => (mem_cellS.1 h).1, fun h => ?_⟩
    obtain ⟨k, -, rfl⟩ := mem_image.1 h
    exact sEdge_cellS c k
  rw [hS]
  refine patchLoss_of_poincare (sunHaar 2) _ he (by norm_num) fun x => ?_
  have := Reads.four_links (space_cor hβ hβ2 hL c y) x
  norm_num at this ⊢
  exact this

end space

/-! ## The time plaquettes -/

section time

variable {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) {n L : ℕ} [NeZero L] (hL : 3 ≤ L)

/-- The two links of a time plaquette. -/
def tEdge (c : Fin n × SliceSite L × Fin 3) (k : Fin 2) : Lk n L := if k = 0 then upL c else loL c

theorem tEdge_injective (c : Fin n × SliceSite L × Fin 3) : Injective (tEdge c) := by
  have h := upL_ne_loL c
  intro a b hab
  unfold tEdge at hab
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases two a with rfl | rfl <;> rcases two b with rfl | rfl
  · rfl
  · simp at hab; exact absurd hab h
  · simp at hab; exact absurd hab.symm h
  · rfl

include hL hβ2 in
/-- **The loss of a time plaquette is at most `1395/10000`.** -/
theorem loss_time (c : Fin n × SliceSite L × Fin 3) (y : Lk n L → SUN 2) :
    PatchLoss (sunHaar 2) (slabW (wilson 2 hβ) y) (cellS (Sum.inl c : Cl n L)) (1395 / 10000) := by
  have hup : (upL c : Lk n L).1 ≠ 0 := Fin.succ_ne_zero _
  by_cases h0 : (loL c : Lk n L).1 = 0
  · have hS : cellS (Sum.inl c : Cl n L) = {upL c} := by
      ext i
      simp only [mem_cellS, lks, mem_insert, mem_singleton]
      refine ⟨fun h => h.1.resolve_right fun h' => h.2 (by rw [h', h0]), fun h => ⟨Or.inl h, by rw [h]; exact hup⟩⟩
    rw [hS]
    intro f
    rw [sum_singleton, sum_singleton]
    have : 0 ≤ ∫ z, (f - fl (sunHaar 2) (slabW (wilson 2 hβ) y) (upL c) f) z ^ 2 * (slabW (wilson 2 hβ) y).w z ∂pr (sunHaar 2) (Lk n L) :=
      integral_nonneg fun z => mul_nonneg (sq_nonneg _) ((slabW (wilson 2 hβ) y).pos z).le
    linarith
  · have he := tEdge_injective c
    have hP : ∀ k, tEdge c k ∈ cellS (Sum.inl c : Cl n L) := fun k => by
      unfold tEdge
      split_ifs
      · exact mem_cellS.2 ⟨by simp [lks], hup⟩
      · exact mem_cellS.2 ⟨by simp [lks], h0⟩
    have hS : cellS (Sum.inl c : Cl n L) = univ.image (tEdge c) := by
      ext i
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := (mem_cellS.1 h).1
        simp only [lks, mem_insert, mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact mem_image.2 ⟨0, mem_univ _, by simp [tEdge]⟩
        · exact mem_image.2 ⟨1, mem_univ _, by simp [tEdge]⟩
      · obtain ⟨k, -, rfl⟩ := mem_image.1 h; exact hP k
    rw [hS]
    set ρ := slabW (wilson 2 hβ) y with hρ
    have hform : ∀ z, Cor2 (sunHaar 2) (fun p => avL (sunHaar 2) [] ρ.w (at2 (tEdge c 0) (tEdge c 1) z p)) (1395 / 10000) := fun z => by
      obtain ⟨C, hC, H, hH, h⟩ := others_field hβ hL (Sum.inl c) he hP y z
      have key : ∀ p, avL (sunHaar 2) [] ρ.w (at2 (tEdge c 0) (tEdge c 1) z p) = Real.exp (-β) * C * twoW qu qu (H 0) (H 1) β p := fun p => by
        show ρ.w _ = _
        rw [at2_ext he]
        set u := update (update (fun k => z (tEdge c k)) 0 p.1) 1 p.2 with hu
        have u0 : u 0 = p.1 := by rw [hu, update_of_ne (by decide), update_self]
        have u1 : u 1 = p.2 := by rw [hu, update_self]
        rw [hρ, slabW_apply, ← mul_prod_erase univ _ (mem_univ (Sum.inl c)), h u]
        have o0 : ov (later n L) y (extend (tEdge c) u z) (upL c) = p.1 := by
          rw [ov_free y _ hup, show upL c = tEdge c 0 by simp [tEdge], he.extend_apply, u0]
        have o1 : ov (later n L) y (extend (tEdge c) u z) (loL c) = p.2 := by
          rw [ov_free y _ h0, show loL c = tEdge c 1 by simp [tEdge], he.extend_apply, u1]
        have e1 : hl (Sum.inl c : Cl n L) (ov (later n L) y (extend (tEdge c) u z)) = p.1 * p.2⁻¹ := by
          show ov _ y _ (upL c) * (ov _ y _ (loL c))⁻¹ = _; rw [o0, o1]
        rw [e1, wilson_w, ← inner_qu, Fin.sum_univ_two, u0, u1, twoW, Real.exp_add (_ + _)]; ring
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

/-! ## The gap -/

/-- **The losses of the plaquettes of the slab** for Wilson's weight on `SU(2)`, `β ≤ 2/5`. -/
theorem slabLoss_su2 {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    SlabLoss (wilson 2 hβ) L (1395 / 10000) (18 / 100) := fun _ y p => by
  rcases p with c | c
  · exact loss_time hβ hβ2 hL c y
  · exact loss_space hβ hβ2 hL c y

/-- **The 4D theory with Wilson's weight on `SU(2)` has a volume-uniform gap for `0 ≤ β ≤ 2/5`.** -/
theorem uniformGap_two_fifths {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) : UniformGap 2 β :=
  (uniformGapW_wilson_iff hβ).1 (uniformGapW_of_slabLoss (wilson 2 hβ) (by norm_num) (by norm_num) (by norm_num)
    fun L _ hL => slabLoss_su2 hβ hβ2 L hL)

/-- The ratio of the transfer operator at every side `L ≥ 3`. -/
theorem two_fifths_hasRatio {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5) (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    HasRatio (transferW (wilson 2 hβ) L) (patchR (1395 / 10000) (18 / 100)) :=
  patch_hasRatio _ hL (by norm_num) (by norm_num) (by norm_num) (slabLoss_su2 hβ hβ2 L hL)

end RH.PatchGap

#print axioms RH.PatchGap.loss_space
#print axioms RH.PatchGap.loss_time
#print axioms RH.PatchGap.uniformGap_two_fifths
#print axioms RH.PatchGap.two_fifths_hasRatio
