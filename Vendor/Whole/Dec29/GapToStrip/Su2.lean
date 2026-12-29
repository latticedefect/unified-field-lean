import Vendor.Whole.Dec29.GapToStrip.Mixing
import Vendor.Whole.Dec29.GapToStrip.Losses
import Vendor.Whole.Dec29.GapToStrip.Torus

/-!
# Mixing of the `SU(2)` lattice theory in every region of spatial links, `0 ≤ β ≤ 11/25`

* `trS_Tq`: a plaquette is `Tq` of its four links as unit quaternions.
* **`full_form`**: in any surroundings the weight, as a function of the four links of a plaquette, is `w4 β H` up to a factor, with fields `‖H k‖ ≤ 5β` from the other plaquettes.
* **`loss_region`**: so in every region of spatial links with any boundary, the time links held too, a time plaquette has the loss `0.145` and a spatial one `0.176`. Through a spatial link go two and four: `2 · 0.145 + 4 · 0.176 = 0.994`.
* **`mix_su2`**: mixing with one rate for every torus, every region and every boundary.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GapToStrip

open MeasureTheory StatementsV3 Function Finset RH.GapStrip RH.OneBox RH.SpectralWeight RH.TransferOperator RH.PatchGap
open scoped InnerProductSpace Quaternion

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] {e : Fin 4 → X} {T : ℕ}

theorem act_trS (N : ℕ) : Act (lkS (shA e)) (trS (shA e) N) where
  cont := (sys_trS (N := N) (shA e)).cont
  le := (sys_trS (N := N) (shA e)).le
  dep p := by simpa using (sys_trS (N := N) (shA e)).dep p

/-- **A plaquette in unit quaternions.** -/
theorem trS_Tq (p : X × Pl) (ω : X × Fin 4 → SUN 2) : trS (shA e) 2 p ω = Tq fun k => qu (ω (eP e p k)) := by
  obtain ⟨h0, h1, h2, h3⟩ := eP_eq (e := e) p
  have hp : ∀ g : SUN 2, 1 - plaq 2 g = YMCentre.Compactified.halfReTr g := fun g => by
    unfold plaq YMCentre.Compactified.halfReTr; push_cast; ring
  unfold trS
  rw [hp, ← qu_re]
  unfold plaq4 Tq
  rw [qu_mul, qu_mul, qu_mul, qu_inv, qu_inv]
  simp only [h0, h1, h2, h3]
  rfl

theorem other_slot : ∀ k : Fin 4, ∃ j : Fin 4, k ≠ j := by decide

/-- The spatial slots of a time plaquette. -/
theorem time_slots : ∀ (pl : Pl) (k : Fin 4), pl.1.1 = 0 → dirP pl k ≠ 0 → k ∈ ({1, 3} : Finset (Fin 4)) := by decide +kernel

/-- The planes through a spatial direction: one with time, two without. -/
theorem planes_time : ∀ ρ : Fin 4, ρ ≠ 0 → (univ.filter fun q : Pl => (q.1.1 = ρ ∨ q.1.2 = ρ) ∧ q.1.1 = 0).card = 1 ∧ (univ.filter fun q : Pl => (q.1.1 = ρ ∨ q.1.2 = ρ) ∧ q.1.1 ≠ 0).card = 2 := by decide +kernel

section form

variable (hT : Tor X e T)
include hT

/-- Another plaquette is linear in the one link it may share. -/
theorem other_plaq {p q : X × Pl} (hq : q ≠ p) (η : X × Fin 4 → SUN 2) : ∃ (c : ℝ) (F : Fin 4 → ℍ[ℝ]), (∀ k, ‖F k‖ ≤ if eP e p k ∈ lkS (shA e) q then 1 else 0) ∧
    ∀ v : Fin 4 → SUN 2, trS (shA e) 2 q (extend (eP e p) v η) = c + ∑ k, ⟪F k, qu (v k)⟫_ℝ := by
  have hi := eP_injective hT p
  by_cases h : ∃ k, eP e p k ∈ lkS (shA e) q
  · obtain ⟨k, hk⟩ := h
    obtain ⟨k', hk'⟩ := mem_lk.1 hk
    set x : Fin 4 → ℍ[ℝ] := fun l => qu (η (eP e q l)) with hx
    have hoff : ∀ l, l ≠ k' → ∀ m, eP e p m ≠ eP e q l := fun l hl m hm => hq (one_plaquette hT (i := eP e q l) (j := eP e q k') (fun h => hl (eP_injective hT q h))
      (mem_lk.2 ⟨l, rfl⟩) (mem_lk.2 ⟨k', rfl⟩) (mem_lk.2 ⟨m, hm⟩) (mem_lk.2 ⟨k, hk'.symm⟩))
    have huniq : ∀ m, eP e p m ∈ lkS (shA e) q → m = k := fun m hm => by
      by_contra hne
      exact hq (one_plaquette hT (fun h => hne (hi h)) hm hk (mem_lk.2 ⟨m, rfl⟩) (mem_lk.2 ⟨k, rfl⟩))
    obtain ⟨F, Fk, Fo⟩ : ∃ F : Fin 4 → ℍ[ℝ], F k = Mq k' x ∧ ∀ m, m ≠ k → F m = 0 := ⟨fun m => if m = k then Mq k' x else 0, if_pos rfl, fun m h => if_neg h⟩
    refine ⟨0, F, fun m => ?_, fun v => ?_⟩
    · by_cases hm : m = k
      · subst hm
        rw [Fk, if_pos hk]
        obtain ⟨j, hj⟩ := other_slot k'
        have := norm_Mq hj (x := x) (fun l _ _ => norm_qu _) (x j)
        rw [update_eq_self, norm_qu] at this
        exact this.le
      · rw [Fo m hm, norm_zero]; split_ifs <;> norm_num
    · rw [trS_Tq]
      have e1 : (fun l => qu (extend (eP e p) v η (eP e q l))) = update x k' (qu (v k)) := by
        funext l
        by_cases hl : l = k'
        · subst hl; rw [update_self, hk', hi.extend_apply]
        · rw [update_of_ne hl, extend_apply' _ _ _ (by rintro ⟨m, hm⟩; exact hoff l hl m hm)]
      rw [e1, Tq_eq k', update_self, Mq_self, zero_add, sum_eq_single k (fun m _ hm => by rw [Fo m hm, inner_zero_left]) (by simp), Fk, real_inner_comm]
  · push Not at h
    refine ⟨trS (shA e) 2 q η, fun _ => 0, fun k => by rw [norm_zero, if_neg (h k)], fun v => ?_⟩
    simp only [inner_zero_left, sum_const_zero, add_zero]
    rw [trS_Tq, trS_Tq]
    congr 1; funext l
    rw [extend_apply' _ _ _ (by rintro ⟨m, hm⟩; exact h m (mem_lk.2 ⟨l, hm.symm⟩))]

/-- **The action as a function of the four links of a plaquette**, in any surroundings. -/
theorem full_form {β : ℝ} (hβ : 0 ≤ β) (p : X × Pl) (η : X × Fin 4 → SUN 2) : ∃ (c : ℝ) (H : Fin 4 → ℍ[ℝ]), (∀ k, ‖H k‖ ≤ 5 * β) ∧
    ∀ v : Fin 4 → SUN 2, β * Sf (trS (shA e) 2) (extend (eP e p) v η) = c + (∑ k, ⟪H k, qu (v k)⟫_ℝ + β * Tq fun k => qu (v k)) := by
  have hi := eP_injective hT p
  choose! c F hF hv using fun q (hq : q ≠ p) => other_plaq hT hq η
  refine ⟨β * ∑ q ∈ univ.erase p, c q, fun k => β • ∑ q ∈ univ.erase p, F q k, fun k => ?_, fun v => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hβ
    calc ‖∑ q ∈ univ.erase p, F q k‖ ≤ ∑ q ∈ univ.erase p, ‖F q k‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ univ.erase p, (if eP e p k ∈ lkS (shA e) q then 1 else 0) := sum_le_sum fun q hq => hF q (mem_erase.1 hq).1 k
      _ = (((univ.erase p).filter fun q => eP e p k ∈ lkS (shA e) q).card : ℝ) := by rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 5 := by
          have h1 := card_through (shA e) (fun μ => shA_injective μ) (eP e p k)
          have h2 : (univ.erase p).filter (fun q => eP e p k ∈ lkS (shA e) q) = (univ.filter fun q => eP e p k ∈ lkS (shA e) q).erase p := by
            ext q; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
          have h3 : p ∈ univ.filter fun q => eP e p k ∈ lkS (shA e) q := mem_filter.2 ⟨mem_univ _, mem_lk.2 ⟨k, rfl⟩⟩
          have h4 := card_erase_add_one h3
          rw [h2]
          exact_mod_cast (by omega : ((univ.filter fun q => eP e p k ∈ lkS (shA e) q).erase p).card ≤ 5)
  · unfold Sf
    rw [← add_sum_erase _ _ (mem_univ p), trS_Tq p, sum_congr rfl fun q hq => hv q (mem_erase.1 hq).1 v, sum_add_distrib, sum_comm]
    simp only [hi.extend_apply, real_inner_smul_left, sum_inner]
    rw [← mul_sum]; ring

/-! ## The losses in a region -/

/-- The slots of a plaquette that are live. -/
theorem region_form {β : ℝ} (hβ : 0 ≤ β) (J : Finset (X × Fin 4)) (σ : X × Fin 4 → SUN 2) (p : X × Pl) {n : ℕ} {s : Fin n → Fin 4} (hs : Injective s) (hA : univ.image s = univ.filter fun k => eP e p k ∈ J) :
    Form β (regW (act_trS (e := e) 2) J σ β) (eP e p) s := by
  have hi := eP_injective hT p
  intro z
  set η := ov J σ z with hη
  obtain ⟨c, H, hH, hv⟩ := full_form hT hβ p η
  refine ⟨Real.exp c, Real.exp_pos _, H, fun k => η (eP e p k), hH, fun u => ?_⟩
  have live : ∀ k, (∃ j, s j = k) ↔ eP e p k ∈ J := fun k => by
    have := Finset.ext_iff.1 hA k
    simpa using this
  have key : ov J σ (extend (eP e p ∘ s) u z) = extend (eP e p) (extend s u fun k => η (eP e p k)) η := by
    funext i
    by_cases h : ∃ k, eP e p k = i
    · obtain ⟨k, rfl⟩ := h
      rw [hi.extend_apply]
      by_cases hk : ∃ j, s j = k
      · have hJ := (live k).1 hk
        obtain ⟨j, rfl⟩ := hk
        rw [hs.extend_apply]
        unfold ov
        rw [if_pos hJ]
        exact (hi.comp hs).extend_apply u z j
      · rw [extend_apply' _ _ _ hk]
        have hJ : eP e p k ∉ J := fun h => hk ((live k).2 h)
        rw [hη]; unfold ov
        rw [if_neg hJ, if_neg hJ]
    · rw [extend_apply' _ _ _ h, hη]
      unfold ov
      by_cases hJ : i ∈ J
      · rw [if_pos hJ, if_pos hJ, extend_apply' _ _ _ (by rintro ⟨j, hj⟩; exact h ⟨s j, hj⟩)]
      · rw [if_neg hJ, if_neg hJ]
  rw [regW_apply, key, hv, Real.exp_add]
  rfl

/-- The spatial links. -/
def spat (X : Type) [Fintype X] : Finset (X × Fin 4) := univ.filter fun i => i.2 ≠ 0

/-- The loss charged to a plaquette. -/
def lossP (p : X × Pl) : ℝ := if p.2.1.1 = 0 then 145 / 1000 else 176 / 1000

theorem loss_region {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 11 / 25) {J : Finset (X × Fin 4)} (hJ : J ⊆ spat X) (σ : X × Fin 4 → SUN 2) (p : X × Pl) :
    PatchLoss (sunHaar 2) (regW (act_trS (e := e) 2) J σ β) (lkS (shA e) p ∩ J) (lossP p) := by
  set A := univ.filter fun k => eP e p k ∈ J with hA
  have h := loss_live (ρ := regW (act_trS (e := e) 2) J σ β) hβ hβ2 (eP_injective hT p) A fun n s hs hsA => region_form hT hβ J σ p hs hsA
  have eA : lkS (shA e) p ∩ J = A.image (eP e p) := by
    ext i
    rw [mem_inter, mem_lk, mem_image]
    constructor
    · rintro ⟨⟨k, rfl⟩, h⟩; exact ⟨k, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, (mem_filter.1 hk).2⟩
  rw [eA]
  unfold lossP
  split_ifs with h0
  · refine h.2 ?_
    have : A ⊆ {1, 3} := fun k hk => by
      have h1 := (mem_filter.1 (hJ (mem_filter.1 hk).2)).2
      exact time_slots p.2 k h0 h1
    exact (card_le_card this).trans (by decide)
  · exact h.1

/-! ## Counting -/

omit hT in
theorem card_through_in (Q : Pl → Prop) [DecidablePred Q] (a : X × Fin 4) :
    (univ.filter fun p : X × Pl => a ∈ lkS (shA e) p ∧ Q p.2).card ≤ 2 * (univ.filter fun q : Pl => (q.1.1 = a.2 ∨ q.1.2 = a.2) ∧ Q q).card := by
  obtain ⟨y, ρ⟩ := a
  have hsh : ∀ μ, Function.Injective (shA e μ) := fun μ => shA_injective μ
  set T := univ.filter fun q : Pl => (q.1.1 = ρ ∨ q.1.2 = ρ) ∧ Q q
  set S₁ := univ.filter fun p : X × Pl => p.1 = y ∧ (p.2.1.1 = ρ ∨ p.2.1.2 = ρ) ∧ Q p.2
  set S₂ := univ.filter fun p : X × Pl => ((p.2.1.2 = ρ ∧ shA e p.2.1.1 p.1 = y) ∨ (p.2.1.1 = ρ ∧ shA e p.2.1.2 p.1 = y)) ∧ Q p.2
  have h1 : S₁.card ≤ T.card := card_le_card_of_injOn Prod.snd (fun p hp => by
    have := (mem_filter.1 (mem_coe.1 hp)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this.2⟩)) fun p hp q hq e => by
    have h1 := (mem_filter.1 (mem_coe.1 hp)).2.1
    have h2 := (mem_filter.1 (mem_coe.1 hq)).2.1
    exact Prod.ext (h1.trans h2.symm) e
  have h2 : S₂.card ≤ T.card := card_le_card_of_injOn Prod.snd (fun p hp => by
    have := (mem_filter.1 (mem_coe.1 hp)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this.1.elim (fun h => Or.inr h.1) fun h => Or.inl h.1, this.2⟩)) fun p hp q hq e => by
    have h1 := (mem_filter.1 (mem_coe.1 hp)).2.1
    have h2 := (mem_filter.1 (mem_coe.1 hq)).2.1
    obtain ⟨x, pl⟩ := p
    obtain ⟨x', pl'⟩ := q
    obtain rfl : pl = pl' := e
    have hlt := pl.2
    refine Prod.ext ?_ rfl
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hsh _ (h1.2.trans h2.2.symm)
    · exact absurd (h2.1.trans h1.1.symm) hlt.ne
    · exact absurd (h1.1.trans h2.1.symm) hlt.ne
    · exact hsh _ (h1.2.trans h2.2.symm)
  have h3 : (univ.filter fun p : X × Pl => (y, ρ) ∈ lkS (shA e) p ∧ Q p.2) ⊆ S₁ ∪ S₂ := fun p hp => by
    obtain ⟨h, hQ⟩ := (mem_filter.1 hp).2
    simp only [lkS, mem_insert, mem_singleton, Prod.mk.injEq] at h
    simp only [S₁, S₂, mem_union, mem_filter, mem_univ, true_and]
    rcases h with h | h | h | h
    · exact Or.inl ⟨h.1.symm, Or.inl h.2.symm, hQ⟩
    · exact Or.inr ⟨Or.inl ⟨h.2.symm, h.1.symm⟩, hQ⟩
    · exact Or.inr ⟨Or.inr ⟨h.2.symm, h.1.symm⟩, hQ⟩
    · exact Or.inl ⟨h.1.symm, Or.inr h.2.symm, hQ⟩
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  change _ ≤ 2 * T.card
  omega

omit hT in
theorem sum_loss (i : X × Fin 4) (hi : i ∈ spat X) : ∑ p ∈ univ.filter (fun p => i ∈ lkS (shA e) p), lossP p ≤ 994 / 1000 := by
  have hρ : i.2 ≠ 0 := (mem_filter.1 hi).2
  obtain ⟨h1, h2⟩ := planes_time i.2 hρ
  have c1 := card_through_in (e := e) (fun q : Pl => q.1.1 = 0) i
  have c2 := card_through_in (e := e) (fun q : Pl => q.1.1 ≠ 0) i
  rw [h1] at c1
  rw [h2] at c2
  unfold lossP
  rw [sum_ite, filter_filter, filter_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have c1' : ((univ.filter fun p : X × Pl => i ∈ lkS (shA e) p ∧ p.2.1.1 = 0).card : ℝ) ≤ 2 := by exact_mod_cast c1
  have c2' : ((univ.filter fun p : X × Pl => i ∈ lkS (shA e) p ∧ ¬ p.2.1.1 = 0).card : ℝ) ≤ 4 := by exact_mod_cast c2
  linarith

omit hT in
theorem card_near (j : X × Fin 4) : (univ.filter fun i => ∃ p, i ∈ lkS (shA e) p ∧ j ∈ lkS (shA e) p).card ≤ 24 := by
  have h1 : (univ.filter fun i => ∃ p, i ∈ lkS (shA e) p ∧ j ∈ lkS (shA e) p) ⊆ (univ.filter fun p => j ∈ lkS (shA e) p).biUnion fun p => lkS (shA e) p := fun i hi => by
    obtain ⟨p, h1, h2⟩ := (mem_filter.1 hi).2
    exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ _, h2⟩, h1⟩
  have h2 := card_biUnion_le_card_mul (univ.filter fun p => j ∈ lkS (shA e) p) (fun p => lkS (shA e) p) 4 fun p _ => card_lkS (shA e) p
  have h3 := card_through (shA e) (fun μ => shA_injective μ) j
  have h4 := card_le_card h1
  omega

/-! ## Mixing -/

/-- The rate. -/
def rateK : ℝ := Real.sqrt (((24 : ℕ) : ℝ) ^ 2 / (((24 : ℕ) : ℝ) ^ 2 + (1 - 994 / 1000)))

omit hT in
theorem rateK_pos : 0 < rateK := Real.sqrt_pos.2 (by positivity)

omit hT in
theorem rateK_lt : rateK < 1 := by
  unfold rateK
  rw [Real.sqrt_lt' one_pos, div_lt_iff₀ (by positivity)]
  norm_num

/-- The constant. -/
def mixC : ℝ := 2 * Real.exp 24 / rateK

omit hT in
theorem mixC_pos : 0 < mixC := div_pos (by positivity) rateK_pos

/-- **The `SU(2)` theory mixes in every region of spatial links**, with any boundary, on every torus, for `0 ≤ β ≤ 11/25`. -/
theorem mix_su2 {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 11 / 25) : Mix (sunHaar 2) (trS (shA e) 2) (spat X) (far e) β mixC rateK := by
  have h := mix_of_loss (sunHaar 2) (act_trS (e := e) 2) (Λ := spat X) (t := far e) (x := β) (s := 994 / 1000) (δ := lossP) (g := 24) (d := 6) hβ (by norm_num) (by norm_num)
    (fun i _ j _ hij => card_le_one.2 fun p hp q hq => by
      have h1 := (mem_filter.1 hp).2
      have h2 := (mem_filter.1 hq).2
      exact one_plaquette hT hij h1.1 h1.2 h2.1 h2.2)
    (fun J hJ σ p => loss_region hT hβ hβ2 hJ σ p) (fun i hi => sum_loss i hi) (card_through (shA e) fun μ => shA_injective μ) card_near far_self
    (fun p a ha j hj => far_one hT p ha hj) (fun a p i hi j hj => far_step hT a p hi hj) (by norm_num)
  intro J hJ a ha σ v n hn ψ cψ bψ hψ
  refine (h J hJ a ha σ v n hn ψ cψ bψ hψ).trans ?_
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le) rateK_pos.le) (pow_nonneg rateK_pos.le _)
  push_cast; linarith

end form

end RH.GapToStrip

end

#print axioms RH.GapToStrip.mix_su2
