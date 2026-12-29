import Vendor.Whole.Dec29.DrumWalls.DrumWalls

/-!
# Why nodes block: a pattern pinned at the walls hands nothing to the neighbours, and that blocks 36, not 7

**Status: speculative and exploratory** (Tom, 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"). The theorems below are proved mathematics; every reading of them as `α`, light, a share of the coupling or the electromagnetic force is a guess, not a result.

Tom, 2026-12-29: "Why nodes block. Prove from the tree that a standing wave pinned at the walls carries no share of the coupling".

**The share, from the tree.** Tom's rule of 2026-12-13 (`RH.ExchangeCoupling`): the coupling is the exchange between neighbours. A cell of the close packing exchanges with
its twelve neighbours through its twelve contacts, the windows. So the share of a pattern on the 144 pairs is what it hands through the windows. The rule that reads it
off is not known, so take every rule there could be: a linear map `ℓ` from patterns to numbers on the twelve windows that respects the cube's moves, `ℓ (R g F) c = ℓ F (g c)`
(`Symmetric`). The plain one reads a pattern at the wall, `F (c, c)` (`wall`).

* **`nodes_block`**: every symmetric rule reads zero on every pattern of the five pinned kinds of `RH.DrumWalls`, at every window.
* **`standing_blocked`**: so a standing wave with a sign, pinned at the walls, carries no share of the coupling by any such rule. This is what was asked.
* **`nodes_count`**: and those are the only kinds so blocked: each of the other five has a pattern that the wall rule sees. By nodes, 36 dimensions carry no share and
  108 do. The 29 pinned dimensions that are not standing waves are blocked as much as the seven.
* **`turns_fix_seven`**, **`turns_fix_dim`**: the patterns that every turn of the cube leaves in place (the 24 moves with determinant one, the turns the two shears make)
  are the patterns with no sign together with the handed ones, `5 + 2 = 7` dimensions. Five of them reach the wall (`turns_fix_reach`).

**What it teaches.** Nodes do block: a pattern that is zero going back and going straight through cannot hand anything to a neighbour by any rule that treats the twelve
windows alike, standing or not. But then nodes give `144 − 36 = 108`, not `137`. The seven of `144 − 7` is not "blocked by nodes". The one seven a symmetry gives is the
patterns the turns do not move: if light is the turning (the shear), a pattern that no turn moves takes no part in it, and `144 − 7 = 137` patterns do. That seven is
the five patterns with no sign, which reach the walls, and the two handed ones; it is the seven of the note of 2026-09-12 (`KISSING_PAIR_ROTATION_PROJECTION`), not the
seven of `RH.TwelveRound.ringing_seven`. The two readings of `144 − 7` use different sevens, and only one of them can be the blocked one.

**Triviality check.** `nodes_block` is the general fact that a symmetric map from a kind into the twelve windows is zero when that kind does not occur among the windows; the
finite input is `pinned_fibres`. `turns_fix_seven` is that averaging over the turns is the part of no sign plus the handed part, `1 + det = 2·[det = 1]`. That the share is
what passes through the windows, and that light is the turning, are readings.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DrumWalls

open Finset RH.TwelveRound

/- The grh-compact port makes the classical instances global; keep the computable ones for the kernel. -/
attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable (K : Type*) [Field K]

/-- **A rule for what the windows hand on**: linear, and the same at every window up to the cube's moves. -/
def Symmetric (ℓ : (Ct × Ct → K) →ₗ[K] (Ct → K)) : Prop := ∀ g F c, ℓ (R K g F) c = ℓ F (act g c)

/-- The plain rule: a pattern read at the wall. -/
def wall : (Ct × Ct → K) →ₗ[K] (Ct → K) where
  toFun F c := F (c, c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem wall_symmetric : Symmetric K (wall K) := fun _ _ _ => rfl

/-- **Nodes block**: every symmetric rule reads zero on every pattern of a pinned kind. -/
theorem nodes_block (ℓ : (Ct × Ct → K) →ₗ[K] (Ct → K)) (hℓ : Symmetric K ℓ) (k : Fin 10) (hk : k ∈ pinnedK) (F : Ct × Ct → K) (hF : F ∈ kind K (chi k)) :
    ℓ F = 0 := by
  obtain ⟨G, rfl⟩ := hF
  funext c
  have hℓ' : ∀ g G' c', ℓ (R K g G') c' = ℓ G' (act g c') := hℓ
  have h' : ∀ c', ∑ g ∈ univ.filter (fun g => act g c = c'), (chi k g : K) = 0 := fun c' => by
    have := congrArg (Int.cast : ℤ → K) (pinned_fibres k hk c c'); push_cast at this; exact this
  rw [P, LinearMap.sum_apply, map_sum, Finset.sum_apply, Pi.zero_apply]
  simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply, hℓ', smul_eq_mul]
  rw [← Finset.sum_fiberwise univ (fun g => act g c)]
  refine Finset.sum_eq_zero fun c' _ => ?_
  rw [Finset.sum_congr rfl (g := fun g => (chi k g : K) * ℓ G c') fun g hg => by rw [(Finset.mem_filter.1 hg).2], ← Finset.sum_mul, h', zero_mul]

/-- **A standing wave with a sign, pinned at the walls, carries no share of the coupling**, by any symmetric rule. -/
theorem standing_blocked [CharZero K] (k : Fin 10) (hk : k ∈ pinnedK ∩ oneFold) (F : Ct × Ct → K) (hs : ∀ g, R K g F = (chi k g : K) • F)
    (ℓ : (Ct × Ct → K) →ₗ[K] (Ct → K)) (hℓ : Symmetric K ℓ) : ℓ F = 0 :=
  nodes_block K ℓ hℓ k (Finset.mem_inter.1 hk).1 F ((seven_standing K).1 k hk F |>.2 hs)

/-- **Nodes block 36 and no more**: the pinned kinds are blocked by every symmetric rule, each other kind is seen by the wall rule; 36 dimensions against 108. -/
theorem nodes_count [CharZero K] :
    (∀ k ∈ pinnedK, ∀ ℓ, Symmetric K ℓ → ∀ F ∈ kind K (chi k), ℓ F = 0) ∧ (∀ k ∉ pinnedK, ∃ F ∈ kind K (chi k), wall K F ≠ 0) ∧
      ∑ k ∈ pinnedK, Module.finrank K (kind K (chi k)) = 36 ∧ ∑ k ∈ univ \ pinnedK, Module.finrank K (kind K (chi k)) = 108 := by
  refine ⟨fun k hk ℓ hℓ F hF => nodes_block K ℓ hℓ k hk F hF, fun k hk => ?_, thirty_six K, by simp only [finrank_kinds]; decide⟩
  obtain ⟨F, hF, h0⟩ := reach_kinds K k hk
  exact ⟨F, hF, fun h => h0 (congrFun h c₀)⟩

/-! ### What the turns leave in place -/

/-- The move through the centre. -/
def centre : Move := (Equiv.refl _, fun _ => -1)

theorem centre_det : chi 3 centre = -1 := by decide +kernel

theorem det_total : ∑ g, (1 + chi 3 g) = 48 := by decide +kernel

theorem one_or_neg : ∀ g, chi 3 g = 1 ∨ chi 3 g = -1 := by decide +kernel

theorem chi_zero (g : Move) : chi 0 g = 1 := rfl

/-- **The patterns every turn leaves in place are the patterns with no sign and the handed ones.** -/
theorem turns_fix_seven [CharZero K] (F : Ct × Ct → K) : (∀ g, chi 3 g = 1 → R K g F = F) ↔ F ∈ kind K (chi 0) ⊔ kind K (chi 3) := by
  obtain ⟨m0, i0, q0⟩ := signs 0 (by decide)
  obtain ⟨m3, i3, q3⟩ := signs 3 (by decide)
  constructor
  · intro h
    have e : P K (chi 0) F + P K (chi 3) F = (48 : K) • F := by
      funext p
      simp only [Pi.add_apply, P_apply, ← Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul, chi_zero]
      have hg : ∀ g, ((1 : ℤ) : K) * F (act g p.1, act g p.2) + (chi 3 g : K) * F (act g p.1, act g p.2) = ((1 + chi 3 g : ℤ) : K) * F p := fun g => by
        rcases one_or_neg g with h1 | h1
        · have := congrFun (h g h1) p; rw [R_apply] at this; rw [this, h1]; push_cast; ring
        · rw [h1]; push_cast; ring
      rw [Finset.sum_congr rfl fun g _ => hg g, ← Finset.sum_mul]
      have := congrArg (Int.cast : ℤ → K) det_total; push_cast at this ⊢; rw [this]
    have hF : F = (48 : K)⁻¹ • (P K (chi 0) F + P K (chi 3) F) := by rw [e, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    rw [hF]
    exact Submodule.smul_mem _ _ (Submodule.add_mem_sup (LinearMap.mem_range_self _ F) (LinearMap.mem_range_self _ F))
  · intro hF g hg
    obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 hF
    have a := (standing_iff K (chi 0) m0 i0 q0 A).1 hA g
    have b := (standing_iff K (chi 3) m3 i3 q3 B).1 hB g
    rw [map_add, a, b, chi_zero, hg]; simp

/-- **Seven of them**: `5 + 2`. -/
theorem turns_fix_dim [CharZero K] : Module.finrank K ↥(kind K (chi 0) ⊔ kind K (chi 3)) = 7 := by
  obtain ⟨m0, i0, q0⟩ := signs 0 (by decide)
  obtain ⟨m3, i3, q3⟩ := signs 3 (by decide)
  have hinf : kind K (chi 0) ⊓ kind K (chi 3) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun F hF => ?_
    have a := (standing_iff K (chi 0) m0 i0 q0 F).1 hF.1 centre
    have b := (standing_iff K (chi 3) m3 i3 q3 F).1 hF.2 centre
    rw [a, centre_det, chi_zero] at b
    have e : F = -F := by push_cast at b; simpa using b
    have : (2 : K) • F = 0 := by
      rw [two_smul]; nth_rw 2 [e]; exact add_neg_cancel F
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (kind K (chi 0)) (kind K (chi 3))
  rw [hinf, finrank_bot, add_zero, finrank_kinds, finrank_kinds] at h
  rw [h]; rfl

/-- Of the seven, the five with no sign reach the wall, and the two handed ones are pinned. -/
theorem turns_fix_reach [CharZero K] : (∃ F ∈ kind K (chi 0), wall K F ≠ 0) ∧ (∀ F ∈ kind K (chi 3), wall K F = 0) ∧
    Module.finrank K (kind K (chi 0)) = 5 ∧ Module.finrank K (kind K (chi 3)) = 2 := by
  refine ⟨(nodes_count K).2.1 0 (by decide), fun F hF => nodes_block K (wall K) (wall_symmetric K) 3 (by decide) F hF, finrank_kinds K 0, finrank_kinds K 3⟩

end RH.DrumWalls

end
