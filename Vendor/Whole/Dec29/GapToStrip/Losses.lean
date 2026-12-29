import Vendor.Whole.Dec29.PatchWide.Gap
import Vendor.Whole.Dec29.GapToStrip.ThreeLinks

/-!
# The loss of a plaquette of `SU(2)` with some of its links held

`e : Fin 4 → I` are the links of a plaquette and `s : ι → Fin 4` picks the live ones. `Form ρ e s`: as a function of the live links the weight is `C · w4 β H`, the held links at some values.

* **`loss_live3`**: three live links, loss `0.176` (`three_links`, from `cor_held` and `cor_one`).
* **`loss_live2`**: two live links, loss `0.145` (`cor_held`), so also `0.176`.
* Four live links are `RH.PatchWide.loss_four`; one or none, `RH.PatchWide.loss_le_one`.

All for `0 ≤ β ≤ 11/25` and any fields of length at most `5β`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GapToStrip

open MeasureTheory StatementsV3 Function Finset RH.SpectralWeight RH.TransferOperator RH.PatchGap RH.PatchWide
open scoped InnerProductSpace Quaternion

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 11 / 25) {I : Type*} [Fintype I] [DecidableEq I] {ρ : Wt (SUN 2) I}

/-- The weight as a function of the live links of a plaquette. -/
def Form (β : ℝ) (ρ : Wt (SUN 2) I) {ι : Type*} (e : Fin 4 → I) (s : ι → Fin 4) : Prop :=
  ∀ z : I → SUN 2, ∃ C : ℝ, 0 < C ∧ ∃ (H : Fin 4 → ℍ[ℝ]) (q : Fin 4 → SUN 2), (∀ k, ‖H k‖ ≤ 5 * β) ∧ ∀ u : ι → SUN 2, ρ.w (extend (e ∘ s) u z) = C * w4 β H (extend s u q)

/-- The two others of four, one of them given. -/
theorem other_of (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∃ m : Fin 4, i ≠ m ∧ j ≠ m ∧ k ≠ m := by revert i j k; decide

theorem other_two (i j : Fin 4) (hij : i ≠ j) : ∃ l m : Fin 4, i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m := by revert i j; decide

theorem third (i j : Fin 3) (hij : i ≠ j) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k := by revert i j; decide

include hβ hβ2 in
/-- The correlation of two live links with the rest of the plaquette held. -/
theorem held_cor {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Fin 4 → I} (he : Injective e) {s : ι → Fin 4} (hs : Injective s) (hform : Form β ρ e s) {i j : ι} (hij : i ≠ j) (z : I → SUN 2) :
    Cor2 (sunHaar 2) (fun p => avL (sunHaar 2) [] ρ.w (at2 ((e ∘ s) i) ((e ∘ s) j) z p)) (145 / 1000) := by
  obtain ⟨C, hC, H, q, hH, hf⟩ := hform z
  have hH2 : ∀ k, ‖H k‖ ≤ 11 / 5 := fun k => (hH k).trans (by linarith)
  have hs' : s i ≠ s j := fun h => hij (hs h)
  obtain ⟨l, m, hil, him, hjl, hjm, hlm⟩ := other_two _ _ hs'
  have := (cor_held hβ hβ2 hH2 (extend s (fun k => z ((e ∘ s) k)) q) hs' hil him hjl hjm hlm).smul hC
  refine (show (fun p => avL (sunHaar 2) [] ρ.w (at2 ((e ∘ s) i) ((e ∘ s) j) z p)) = _ from funext fun p => ?_) ▸ this
  show ρ.w _ = _
  rw [at2_ext (he.comp hs), hf, ext_update hs, ext_update hs]; rfl

include hβ hβ2 in
/-- **Two live links.** -/
theorem loss_live2 {e : Fin 4 → I} (he : Injective e) {s : Fin 2 → Fin 4} (hs : Injective s) (hform : Form β ρ e s) {δ : ℝ} (hδ : 145 / 1000 ≤ δ) (hδ1 : δ ≤ 1) : PatchLoss (sunHaar 2) ρ (univ.image (e ∘ s)) δ := by
  have he' := he.comp hs
  refine patchLoss_of_poincare (sunHaar 2) ρ he' hδ1 fun x => ?_
  have h1 := Reads.two_angles (R := rd (sunHaar 2) ρ (e ∘ s)) (A := ∅) (B := {0}) (C := {1}) (empty_subset _) (empty_subset _) (c := 145 / 1000)
    (by norm_num) (fun u hu v hv h => pair_of_cor2 (sunHaar 2) ρ he' (i := 0) (j := 1) (by decide) (notMem_empty _) (notMem_empty _) (l := [])
      (fun k _ h2 h3 => absurd (show k = 0 ∨ k = 1 by revert k; decide) (by tauto)) (by simp) (by norm_num) (held_cor hβ hβ2 he hs hform (by decide)) (by simpa using hu) (by simpa using hv) h) x
  have e0 : (univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (univ.erase (1 : Fin 2)) = {0} := by decide
  rw [Fin.sum_univ_two, e0, e1]
  have h2 : 0 ≤ (δ - 145 / 1000) * ‖x - (rd (sunHaar 2) ρ (e ∘ s)).Q ∅ x‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

include hβ hβ2 in
/-- The correlations of three live links. -/
theorem cor3_of_form {e : Fin 4 → I} (he : Injective e) {s : Fin 3 → Fin 4} (hs : Injective s) (hform : Form β ρ e s) : Cor3 (rd (sunHaar 2) ρ (e ∘ s)) := by
  intro A i j hij hi hj u hu v hv h0
  have he' := he.comp hs
  obtain ⟨k, hik, hjk, hk⟩ := third i j hij
  by_cases hkA : k ∈ A
  · have cA : A = {k} := by
      ext l
      rw [mem_singleton]
      refine ⟨fun h => ?_, fun h => h ▸ hkA⟩
      rcases hk l with rfl | rfl | rfl
      · exact absurd h hi
      · exact absurd h hj
      · rfl
    rw [show Reads.kap (145 / 1000) (145 / 1000) (63 / 1000) A.card = 145 / 1000 by rw [cA, card_singleton]; norm_num [Reads.kap]]
    refine pair_of_cor2 (sunHaar 2) ρ he' hij hi hj (l := []) (fun l h1 h2 h3 => ?_) (by simp) (by norm_num) (held_cor hβ hβ2 he hs hform hij) hu hv h0
    rcases hk l with rfl | rfl | rfl
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact absurd hkA h1
  · have cA : A = ∅ := eq_empty_of_forall_notMem fun l h => by
      rcases hk l with rfl | rfl | rfl
      · exact hi h
      · exact hj h
      · exact hkA h
    rw [show Reads.kap (145 / 1000) (145 / 1000) (63 / 1000) A.card = 63 / 1000 by rw [cA, card_empty]; norm_num [Reads.kap]]
    refine pair_of_cor2 (sunHaar 2) ρ he' hij hi hj (l := [(e ∘ s) k]) (fun l h1 h2 h3 => ?_) (fun a ha => ⟨k, hkA, hik.symm, hjk.symm, by simpa using ha⟩) (by norm_num) (fun z => ?_) hu hv h0
    · rcases hk l with rfl | rfl | rfl
      · exact absurd rfl h2
      · exact absurd rfl h3
      · exact List.mem_singleton.2 rfl
    · obtain ⟨C, hC, H, q, hH, hf⟩ := hform z
      have hH2 : ∀ k, ‖H k‖ ≤ 11 / 5 := fun k => (hH k).trans (by linarith)
      have s1 : s i ≠ s j := fun h => hij (hs h)
      have s2 : s i ≠ s k := fun h => hik (hs h)
      have s3 : s j ≠ s k := fun h => hjk (hs h)
      obtain ⟨m, m1, m2, m3⟩ := other_of _ _ _ s1 s2 s3
      have := (cor_one hβ hβ2 hH2 (extend s (fun k => z ((e ∘ s) k)) q) s1 s2 m1 s3 m2 m3).smul hC
      refine (show (fun p => avL (sunHaar 2) [(e ∘ s) k] ρ.w (at2 ((e ∘ s) i) ((e ∘ s) j) z p)) = _ from funext fun p => ?_) ▸ this
      show ∫ g, ρ.w (update (at2 ((e ∘ s) i) ((e ∘ s) j) z p) ((e ∘ s) k) g) ∂(sunHaar 2) = _
      simp only [at2_ext he', ← ext_update he', hf]
      rw [integral_const_mul]
      simp only [ext_update hs]; rfl

include hβ hβ2 in
/-- **Three live links.** -/
theorem loss_live3 {e : Fin 4 → I} (he : Injective e) {s : Fin 3 → Fin 4} (hs : Injective s) (hform : Form β ρ e s) : PatchLoss (sunHaar 2) ρ (univ.image (e ∘ s)) (176 / 1000) := by
  refine patchLoss_of_poincare (sunHaar 2) ρ (he.comp hs) (by norm_num) fun x => ?_
  have := three_links (cor3_of_form hβ hβ2 he hs hform) x
  norm_num at this ⊢
  exact this

include hβ hβ2 in
/-- **Any live set of the links of a plaquette.** -/
theorem loss_live {e : Fin 4 → I} (he : Injective e) (A : Finset (Fin 4)) (hform : ∀ (n : ℕ) (s : Fin n → Fin 4), Injective s → univ.image s = A → Form β ρ e s) : PatchLoss (sunHaar 2) ρ (A.image e) (176 / 1000) ∧ (A.card ≤ 2 → PatchLoss (sunHaar 2) ρ (A.image e) (145 / 1000)) := by
  obtain ⟨n, hn⟩ : ∃ n, A.card = n := ⟨_, rfl⟩
  set s : Fin n → Fin 4 := fun i => A.orderEmbOfFin hn i with hs
  have is : Injective s := (A.orderEmbOfFin hn).injective
  have sm : StrictMono s := (A.orderEmbOfFin hn).strictMono
  have hA : univ.image s = A := by
    ext k
    simp only [mem_image, mem_univ, true_and, hs]
    exact Set.ext_iff.1 (A.range_orderEmbOfFin hn) k
  have hF := hform n s is hA
  have eA : A.image e = univ.image (e ∘ s) := by rw [← image_image, hA]
  have n4 : n ≤ 4 := by rw [← hn]; exact (card_le_univ A).trans (by simp)
  rw [hn, eA]
  clear_value s
  interval_cases n
  · have : univ.image (e ∘ s) = ∅ := image_eq_empty.2 (eq_empty_of_forall_notMem fun x => x.elim0)
    rw [this]
    exact ⟨loss_le_one _ (Or.inl rfl) (by norm_num), fun _ => loss_le_one _ (Or.inl rfl) (by norm_num)⟩
  · have : univ.image (e ∘ s) = {e (s 0)} := by simp
    rw [this]
    exact ⟨loss_le_one _ (Or.inr ⟨_, rfl⟩) (by norm_num), fun _ => loss_le_one _ (Or.inr ⟨_, rfl⟩) (by norm_num)⟩
  · exact ⟨loss_live2 hβ hβ2 he is hF (by norm_num) (by norm_num), fun _ => loss_live2 hβ hβ2 he is hF le_rfl (by norm_num)⟩
  · exact ⟨loss_live3 hβ hβ2 he is hF, fun h => absurd h (by norm_num)⟩
  · refine ⟨?_, fun h => absurd h (by norm_num)⟩
    refine loss_four hβ hβ2 (he.comp is) fun z => ?_
    obtain ⟨C, hC, H, q, hH, hf⟩ := hF z
    -- the four links in the order of `s`: the order is the identity
    have hsid : s = id := by
      have h0 := Fin.lt_def.1 (sm (show (0 : Fin 4) < 1 by decide))
      have h1 := Fin.lt_def.1 (sm (show (1 : Fin 4) < 2 by decide))
      have h2 := Fin.lt_def.1 (sm (show (2 : Fin 4) < 3 by decide))
      have h3 := (s 3).isLt
      funext k
      apply Fin.ext
      fin_cases k
      · show (s 0).val = 0; omega
      · show (s 1).val = 1; omega
      · show (s 2).val = 2; omega
      · show (s 3).val = 3; omega
    subst hsid
    refine ⟨C, hC, H, hH, fun u => ?_⟩
    rw [hf u]
    congr 2
    exact (funext fun k => (injective_id.extend_apply u q k))

end RH.GapToStrip

end

#print axioms RH.GapToStrip.loss_live
