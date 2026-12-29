import Vendor.Whole.Dec29.PatchWide.Energy
import Vendor.Whole.Dec29.PatchWide.Plaq
import Vendor.Whole.Dec25.PatchGap.SlabSU2
import Vendor.Whole.Dec29.YMLight.PatchEnds

/-!
# The mass gap of the `SU(2)` lattice theory up to `β = 11/25`

Tom, 2026-12-29: "Raise 2/5".

No hypothesis. `RH.PatchGap.uniformGap_two_fifths` had the range `β ≤ 2/5`, where its criterion `2 δt + 4 δs < 1` stood at `0.999`. Here the two losses are proved smaller, `δt = 0.145` for a time plaquette and `δs = 0.176` for a spatial one at the larger coupling, so the criterion stands at `0.994`.

* **`endLoss_wide`**: these losses in the slab with both ends held, `β ≤ 11/25`.
* **`smallBox_wide`**, **`uniformGap_wide`**: the small box and the gap in every volume, by `RH.YMLight.eventually_defB_small_of_endLoss`.

What made room: the second order of the coupling of two links bounded as an operator (`second_order`), and the energy of a plaquette function with no one-link part (`energy`), `1.57` where `1.33` was used and `2` is the value without coupling.

**What it is not.** `11/25` is still strong coupling. The crossover of `SU(2)` is near `β = 2.2`. A plaquette charged as a unit cannot reach it: with the correlation of two links at its leading value `β/4` the same argument ends near `β = 1/2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchWide

open MeasureTheory StatementsV3 Filter Topology Function Finset RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge RH.PatchGap RH.YMLight
open YMCentre.Compactified (halfReTr)
open scoped InnerProductSpace Quaternion

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## The losses from the form of the weight -/

section losses

variable {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 11 / 25) {n L : ℕ} [NeZero L] {ρ : Wt (SUN 2) (Lk n L)}

include hβ hβ2 in
/-- The correlations of four links in the weight `w4`, for any weight of that form (`RH.PatchGap.space_cor`). -/
theorem cor_of_form {e : Fin 4 → Lk n L} (he : Injective e) (hform : ∀ z, ∃ C : ℝ, 0 < C ∧ ∃ H : Fin 4 → ℍ[ℝ], (∀ k, ‖H k‖ ≤ 5 * β) ∧ ∀ u : Fin 4 → SUN 2, ρ.w (extend e u z) = C * w4 β H u) :
    (rd (sunHaar 2) ρ e).PairCor (145 / 1000) (63 / 1000) (314 / 10000) := by
  intro A i j hij hi hj u hu v hv h0
  obtain ⟨l, m, hil, him, hjl, hjm, hlm, h⟩ := split_sets A i j hij hi hj
  have hH2 : ∀ {H : Fin 4 → ℍ[ℝ]}, (∀ k, ‖H k‖ ≤ 5 * β) → ∀ k, ‖H k‖ ≤ 11 / 5 := fun hH k => (hH k).trans (by linarith)
  rcases h with ⟨hA, hk⟩ | ⟨hA, hlA, hk⟩ | ⟨hA, hlA, hmA, hk⟩
  · rw [hA]
    refine pair_of_cor2 (sunHaar 2) ρ he hij hi hj (l := []) (fun k h1 h2 h3 => absurd (hk k h1) (by tauto)) (by simp) (κ := 145 / 1000) (by norm_num)
      (fun z => ?_) hu hv h0
    obtain ⟨C, hC, H, hH, hf⟩ := hform z
    have := (cor_held hβ hβ2 (hH2 hH) (fun k => z (e k)) hij hil him hjl hjm hlm).smul hC
    refine (show (fun p => avL (sunHaar 2) [] ρ.w (at2 (e i) (e j) z p)) = _ from funext fun p => ?_) ▸ this
    show ρ.w _ = _
    rw [at2_ext he, hf]; rfl
  · rw [hA]
    refine pair_of_cor2 (sunHaar 2) ρ he hij hi hj (l := [e l]) (fun k h1 h2 h3 => ?_) (fun s hs => ⟨l, hlA, hil.symm, hjl.symm, by simpa using hs⟩)
      (κ := 63 / 1000) (by norm_num) (fun z => ?_) hu hv h0
    · rcases hk k h1 with h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · rw [h]; exact List.mem_singleton.2 rfl
    obtain ⟨C, hC, H, hH, hf⟩ := hform z
    have := (cor_one hβ hβ2 (hH2 hH) (fun k => z (e k)) hij hil him hjl hjm hlm).smul hC
    refine (show (fun p => avL (sunHaar 2) [e l] ρ.w (at2 (e i) (e j) z p)) = _ from funext fun p => ?_) ▸ this
    show ∫ g, ρ.w (update (at2 (e i) (e j) z p) (e l) g) ∂(sunHaar 2) = _
    simp only [at2_ext he, ← ext_update he, hf]
    rw [integral_const_mul]; rfl
  · rw [hA]
    refine pair_of_cor2 (sunHaar 2) ρ he hij hi hj (l := [e l, e m]) (fun k h1 h2 h3 => ?_) (fun s hs => ?_)
      (κ := 314 / 10000) (by norm_num) (fun z => ?_) hu hv h0
    · rcases hk k with h | h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · rw [h]; exact List.mem_cons_self
      · rw [h]; exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨l, hlA, hil.symm, hjl.symm, rfl⟩
      · exact ⟨m, hmA, him.symm, hjm.symm, by simpa using hs⟩
    obtain ⟨C, hC, H, hH, hf⟩ := hform z
    have := (cor_two hβ hβ2 (hH2 hH) (fun k => z (e k)) hij hil him hjl hjm hlm).smul hC
    refine (show (fun p => avL (sunHaar 2) [e l, e m] ρ.w (at2 (e i) (e j) z p)) = _ from funext fun p => ?_) ▸ this
    show ∫ g, ∫ g', ρ.w (update (update (at2 (e i) (e j) z p) (e l) g) (e m) g') ∂(sunHaar 2) ∂(sunHaar 2) = _
    simp only [at2_ext he, ← ext_update he, hf]
    simp only [integral_const_mul]; rfl

include hβ hβ2 in
/-- The loss of four links. -/
theorem loss_four {e : Fin 4 → Lk n L} (he : Injective e) (hform : ∀ z, ∃ C : ℝ, 0 < C ∧ ∃ H : Fin 4 → ℍ[ℝ], (∀ k, ‖H k‖ ≤ 5 * β) ∧ ∀ u : Fin 4 → SUN 2, ρ.w (extend e u z) = C * w4 β H u) :
    PatchLoss (sunHaar 2) ρ (univ.image e) (176 / 1000) := by
  refine patchLoss_of_poincare (sunHaar 2) _ he (by norm_num) fun x => ?_
  have := four_links (cor_of_form hβ hβ2 he hform) x
  norm_num at this ⊢
  exact this

include hβ hβ2 in
/-- The loss of two links. -/
theorem loss_two {e : Fin 2 → Lk n L} (he : Injective e)
    (hform : ∀ z, ∃ C : ℝ, 0 < C ∧ ∃ H : Fin 2 → ℍ[ℝ], (∀ k, ‖H k‖ ≤ 5 * β) ∧ ∀ u : Fin 2 → SUN 2, ρ.w (extend e u z) = C * twoW qu qu (H 0) (H 1) β (u 0, u 1)) :
    PatchLoss (sunHaar 2) ρ (univ.image e) (145 / 1000) := by
  have hcor : ∀ z, Cor2 (sunHaar 2) (fun p => avL (sunHaar 2) [] ρ.w (at2 (e 0) (e 1) z p)) (145 / 1000) := fun z => by
    obtain ⟨C, hC, H, hH, h⟩ := hform z
    have key : ∀ p, avL (sunHaar 2) [] ρ.w (at2 (e 0) (e 1) z p) = C * twoW qu qu (H 0) (H 1) β p := fun p => by
      show ρ.w _ = _
      rw [at2_ext he, h, update_self, update_of_ne (by decide), update_self]
    have cR : Continuous fun p => avL (sunHaar 2) [] ρ.w (at2 (e 0) (e 1) z p) := ρ.w.continuous.comp (continuous_at2 _ _ z)
    refine near_cor spin_qu spin_qu (h := H 0) (k := H 1) (b := β) (θ := 0) (C := C) ((hH 0).trans (by linarith)) ((hH 1).trans (by linarith))
      hβ hβ2 cR hC le_rfl zero_lt_one (fun p => ?_) (fun p => (key p).le) ?_
    · rw [sub_zero, mul_one]; exact (key p).ge
    · have := kap2_mono hβ hβ2
      have h2 : kap2 (11 / 25) ≤ 145 / 1000 := by unfold kap2; norm_num
      linarith
  refine patchLoss_of_poincare (sunHaar 2) ρ he (by norm_num) fun x => ?_
  have h1 := Reads.two_angles (R := rd (sunHaar 2) ρ e) (A := ∅) (B := {0}) (C := {1}) (empty_subset _) (empty_subset _) (c := 145 / 1000)
    (by norm_num) (fun u hu v hv h => pair_of_cor2 (sunHaar 2) ρ he (i := 0) (j := 1) (by decide) (notMem_empty _) (notMem_empty _) (l := [])
      (fun k _ h2 h3 => absurd (show k = 0 ∨ k = 1 by revert k; decide) (by tauto)) (by simp) (by norm_num) hcor (by simpa using hu) (by simpa using hv) h) x
  have e0 : (univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (univ.erase (1 : Fin 2)) = {0} := by decide
  rw [Fin.sum_univ_two, e0, e1]
  linarith

/-- A patch of one link has no loss, and one of none. -/
theorem loss_le_one (S : Finset (Lk n L)) (hS : S = ∅ ∨ ∃ i, S = {i}) {δ : ℝ} (hδ : 0 ≤ δ) : PatchLoss (sunHaar 2) ρ S δ := by
  intro f
  rcases hS with rfl | ⟨i, rfl⟩
  · simp
  · rw [sum_singleton, sum_singleton]
    have : 0 ≤ ∫ z, (f - fl (sunHaar 2) ρ i f) z ^ 2 * ρ.w z ∂pr (sunHaar 2) (Lk n L) := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (ρ.pos z).le
    nlinarith

end losses

/-! ## Both ends held -/

section held

variable {β : ℝ} (hβ : 0 ≤ β) {n L : ℕ} [NeZero L]

/-- The configuration with the last slice overwritten by `V`. -/
def pin (V : SliceConfig 2 L) (z : Lk n L → SUN 2) : Lk n L → SUN 2 := ov (early n L) (still n V) z

theorem mem_early {i : Lk n L} : i ∈ early n L ↔ i.1 ≠ Fin.last n := by simp [early]

/-- The slab with both ends held is the slab with the slice `0` held, at the pinned configuration. -/
theorem endW_slab (ω : PlaqWeight 2) (hn : 1 ≤ n) (U V : SliceConfig 2 L) (z : Lk n L → SUN 2) : (endW ω U V).w z = (slabW ω (still n U)).w (pin V z) := by
  show rho ω (ov (middle n L) (ends n U V) z) = rho ω (ov (later n L) (still n U) (pin V z))
  congr 1
  funext i
  have hl0 := last_ne_zero hn
  unfold pin
  simp only [ov, early, later, middle, ends, still, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : i.1 = Fin.last n
  · simp [h1, hl0]
  · by_cases h0 : i.1 = 0
    · simp [h0, Ne.symm hl0]
    · simp [h0, h1]

/-- Overwriting links before the last slice does not see the pin. -/
theorem pin_extend {ι : Type*} {e : ι → Lk n L} (he : Injective e) (hl : ∀ k, (e k).1 ≠ Fin.last n) (V : SliceConfig 2 L) (u : ι → SUN 2) (z : Lk n L → SUN 2) : pin V (extend e u z) = extend e u (pin V z) := by
  funext s
  by_cases h : ∃ k, e k = s
  · obtain ⟨k, rfl⟩ := h
    rw [he.extend_apply]
    unfold pin ov
    rw [if_pos (mem_early.2 (hl k)), he.extend_apply]
  · rw [extend_apply' _ _ _ h]
    unfold pin ov
    rw [extend_apply' _ _ _ h]

/-- **The slab as a function of the two links of a time plaquette.** -/
theorem time_form (hL : 3 ≤ L) (c : Fin n × SliceSite L × Fin 3) (h0 : (loL c : Lk n L).1 ≠ 0) (y z : Lk n L → SUN 2) : ∃ C : ℝ, 0 < C ∧ ∃ H : Fin 2 → ℍ[ℝ], (∀ k, ‖H k‖ ≤ 5 * β) ∧
    ∀ u : Fin 2 → SUN 2, (slabW (wilson 2 hβ) y).w (extend (tEdge c) u z) = C * twoW qu qu (H 0) (H 1) β (u 0, u 1) := by
  have hup : (upL c : Lk n L).1 ≠ 0 := Fin.succ_ne_zero _
  have he := tEdge_injective c
  have hP : ∀ k, tEdge c k ∈ cellS (Sum.inl c : Cl n L) := fun k => by
    unfold tEdge
    split_ifs
    · exact mem_cellS.2 ⟨by simp [lks], hup⟩
    · exact mem_cellS.2 ⟨by simp [lks], h0⟩
  obtain ⟨C, hC, H, hH, h⟩ := others_field hβ hL (Sum.inl c) he hP y z
  refine ⟨Real.exp (-β) * C, by positivity, H, hH, fun u => ?_⟩
  rw [slabW_apply, ← mul_prod_erase univ _ (mem_univ (Sum.inl c)), h u]
  have o0 : ov (later n L) y (extend (tEdge c) u z) (upL c) = u 0 := by
    rw [ov_free y _ hup, show upL c = tEdge c 0 by simp [tEdge], he.extend_apply]
  have o1 : ov (later n L) y (extend (tEdge c) u z) (loL c) = u 1 := by
    rw [ov_free y _ h0, show loL c = tEdge c 1 by simp [tEdge], he.extend_apply]
  have e1 : hl (Sum.inl c : Cl n L) (ov (later n L) y (extend (tEdge c) u z)) = u 0 * (u 1)⁻¹ := by
    show ov _ y _ (upL c) * (ov _ y _ (loL c))⁻¹ = _; rw [o0, o1]
  rw [e1, wilson_w, ← inner_qu, Fin.sum_univ_two, twoW, Real.exp_add (_ + _)]; ring

/-- **The losses with both ends held**, for Wilson's weight on `SU(2)`, `β ≤ 2/5`. -/
theorem endLoss_wide (hβ2 : β ≤ 11 / 25) (hL : 3 ≤ L) : EndLoss (wilson 2 hβ) L (145 / 1000) (176 / 1000) := fun n U V p => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases p with c | c <;> exact Fin.elim0 c.1
  rcases p with c | c
  · -- a time plaquette
    show PatchLoss (sunHaar 2) (endW (wilson 2 hβ) U V) (cellM (Sum.inl c)) (145 / 1000)
    have hmem : ∀ i : Lk n L, i ∈ cellM (Sum.inl c : Cl n L) ↔ (i = upL c ∨ i = loL c) ∧ i ∈ middle n L := fun i => by unfold cellM; rw [Finset.mem_filter]; simp [lks]
    by_cases h1 : (upL c : Lk n L) ∈ middle n L
    · by_cases h2 : (loL c : Lk n L) ∈ middle n L
      · have hS : cellM (Sum.inl c : Cl n L) = univ.image (tEdge c) := by
          ext i
          rw [hmem]
          constructor
          · rintro ⟨rfl | rfl, -⟩
            · exact mem_image.2 ⟨0, mem_univ _, by simp [tEdge]⟩
            · exact mem_image.2 ⟨1, mem_univ _, by simp [tEdge]⟩
          · intro h
            obtain ⟨k, -, rfl⟩ := mem_image.1 h
            unfold tEdge
            split_ifs
            · exact ⟨Or.inl rfl, h1⟩
            · exact ⟨Or.inr rfl, h2⟩
        rw [hS]
        refine loss_two hβ hβ2 (tEdge_injective c) fun z => ?_
        obtain ⟨C, hC, H, hH, h⟩ := time_form hβ hL c (mem_middle.1 h2).1 (still n U) (pin V z)
        refine ⟨C, hC, H, hH, fun u => ?_⟩
        rw [endW_slab _ hn, pin_extend (tEdge_injective c) (fun k => by unfold tEdge; split_ifs; exacts [(mem_middle.1 h1).2, (mem_middle.1 h2).2]), h u]
      · refine loss_le_one _ (Or.inr ⟨upL c, ?_⟩) (by norm_num)
        ext i
        rw [hmem, mem_singleton]
        exact ⟨fun h => h.1.resolve_right fun h' => h2 (h' ▸ h.2), fun h => ⟨Or.inl h, h ▸ h1⟩⟩
    · by_cases h2 : (loL c : Lk n L) ∈ middle n L
      · refine loss_le_one _ (Or.inr ⟨loL c, ?_⟩) (by norm_num)
        ext i
        rw [hmem, mem_singleton]
        exact ⟨fun h => h.1.resolve_left fun h' => h1 (h' ▸ h.2), fun h => ⟨Or.inr h, h ▸ h2⟩⟩
      · refine loss_le_one _ (Or.inl ?_) (by norm_num)
        ext i
        rw [hmem]
        refine ⟨fun h => ?_, fun h => absurd h (notMem_empty i)⟩
        rcases h with ⟨rfl | rfl, h⟩
        · exact absurd h h1
        · exact absurd h h2
  · -- a spatial plaquette
    show PatchLoss (sunHaar 2) (endW (wilson 2 hβ) U V) (cellM (Sum.inr c)) (176 / 1000)
    have he := sEdge_injective (n := n) (by omega : 2 ≤ L) c
    by_cases h1 : c.1.succ = Fin.last n
    · refine loss_le_one _ (Or.inl ?_) (by norm_num)
      ext i
      refine ⟨fun h => ?_, fun h => absurd h (notMem_empty i)⟩
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h
      obtain ⟨k, -, rfl⟩ := mem_image.1 h2
      exact absurd ((sEdge_time c k).trans h1) (mem_middle.1 h3).2
    · have hS : cellM (Sum.inr c : Cl n L) = univ.image (sEdge c) := by
        ext i
        refine ⟨fun h => (Finset.mem_filter.1 h).1, fun h => ?_⟩
        obtain ⟨k, -, rfl⟩ := mem_image.1 h
        exact Finset.mem_filter.2 ⟨mem_image_of_mem _ (mem_univ k), mem_middle.2 (by rw [sEdge_time]; exact ⟨Fin.succ_ne_zero _, h1⟩)⟩
      rw [hS]
      refine loss_four hβ hβ2 he fun z => ?_
      obtain ⟨C, hC, H, hH, h⟩ := space_form hβ hL c (still n U) (pin V z)
      refine ⟨C, hC, H, hH, fun u => ?_⟩
      rw [endW_slab _ hn, pin_extend he (fun k => by rw [sEdge_time]; exact h1), h u]

end held

/-! ## The box and the gap -/

/-- **The small box of `SU(2)` for `0 ≤ β ≤ 11/25`.** -/
theorem smallBox_wide {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 11 / 25) : RH.OneBox.SmallBox 2 β := by
  have h := eventually_defB_small_of_endLoss (wilson 2 hβ) (δt := 145 / 1000) (δs := 176 / 1000) (by norm_num) (by norm_num) (by norm_num) fun L _ hL => endLoss_wide hβ hβ2 hL
  obtain ⟨L, hL, hL2⟩ := (h.and (eventually_ge_atTop 2)).exists
  rw [RH.SameTable.defB_wilson] at hL
  exact ⟨L, hL2, hL.trans_lt (by norm_num)⟩

/-- **The mass gap of the four-dimensional `SU(2)` lattice theory, in every volume, for `0 ≤ β ≤ 11/25`.** -/
theorem uniformGap_wide {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 11 / 25) : UniformGap 2 β := RH.OneBox.uniformGap_of_smallBox hβ (smallBox_wide hβ hβ2)

end RH.PatchWide

end

#print axioms RH.PatchWide.endLoss_wide
#print axioms RH.PatchWide.smallBox_wide
#print axioms RH.PatchWide.uniformGap_wide
