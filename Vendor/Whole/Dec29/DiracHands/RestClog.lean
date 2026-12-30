import Vendor.Whole.Dec29.FractalFabric.ThickClog

/-!
# The cheapest clog between walls at rest, and the string at its price

Tom, 2026-12-29: "build the one-handed instanton between walls at rest", "its got to find a stable wiggle".

The tile has `5l` places each way, the walls at rest are the flat sheet with one unit of flux (`RH.ThickClog.std (E0 l) (E1 l)`, rigid by
`tile_rigid`), and the clog is the second unit at the spot. Inside, the holonomy across the tile along `3` has to turn from `+1` to `−1` past
the spot: a layer where it has real part `0`, through which the short sheet's flux passes, the wiggle that `RH.ClogLimit`'s `Odd`, `Tally` and
`drift` hold steady. As there (`RH.ClogLimit.exists_least`), the configuration is found by compactness, not written down.

* `restSet`: the links of the tile whose seen links off the inside are the walls at rest.
* **`exists_rest_min`**: a cheapest clog between walls at rest exists: no other field at rest costs less.
* **`restPrice`**, `restPrice_le_trial`: its price, at most the action of the thick clog of `TilePays`, `< 461`.
* **`rest_area`**: the string costs in proportion to its area at the rate `restPrice l + ε`, for every `ε > 0`: the price of the cheapest clog
  at rest, in place of the `461` of one explicit field.

**Not here.** The size of `restPrice l`: computed, `6.67`, `9.07`, `9.47` at `l = 2, 3, 4` (`compute/thick_clog.py`). With the walls a fixed
`5l` apart it does not tend to `π²` but to a hair above it, the cost of the tail that the walls cut off (`RestFar.lean`: as the walls recede
the price falls to `farPrice l`, and it is `farPrice l` whose limit should be `π²`). That limit, and that the cheapest field at rest has one
hand in the limit, as the cheapest closed clog does (`RH.ClogLimit.cheapest_one_hand`), are not proved.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThickClog

open Real Finset StatementsV3 RH.ClogString

variable {l : ℕ} [NeZero l]

/-- **The fields of the tile at rest**: every link that a face sees and that is not inside is the wall at rest. -/
def restSet (l : ℕ) [NeZero l] : Set (Lk (5 * l) l → G) :=
  {V | ∀ a : Lk (5 * l) l, used (5 * l) a.1.2.1 a.1.2.2.1 a.1.2.2.2 → ¬isIn a → V a = std (E0 l) (E1 l) a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2}

theorem restSet_closed : IsClosed (restSet l) := by
  have h : restSet l = ⋂ a : Lk (5 * l) l, {V : Lk (5 * l) l → G | used (5 * l) a.1.2.1 a.1.2.2.1 a.1.2.2.2 → ¬isIn a → V a = std (E0 l) (E1 l) a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2} := by
    ext V; simp [restSet]
  rw [h]
  refine isClosed_iInter fun a => ?_
  by_cases hu : used (5 * l) a.1.2.1 a.1.2.2.1 a.1.2.2.2 ∧ ¬isIn a
  · have : {V : Lk (5 * l) l → G | used (5 * l) a.1.2.1 a.1.2.2.1 a.1.2.2.2 → ¬isIn a → V a = std (E0 l) (E1 l) a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2} = {V | V a = std (E0 l) (E1 l) a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2} := by
      ext V; simp only [Set.mem_ofPred_eq]; exact ⟨fun h => h hu.1 hu.2, fun h _ _ => h⟩
    rw [this]
    exact isClosed_eq (continuous_apply a) continuous_const
  · have : {V : Lk (5 * l) l → G | used (5 * l) a.1.2.1 a.1.2.2.1 a.1.2.2.2 → ¬isIn a → V a = std (E0 l) (E1 l) a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2} = Set.univ := by
      ext V; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro h1 h2; exact absurd ⟨h1, h2⟩ hu
    rw [this]; exact isClosed_univ

/-- The links of the thick clog. -/
def trialV (l : ℕ) [NeZero l] : Lk (5 * l) l → G := fun a => trial l a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2

theorem trialV_rest : trialV l ∈ restSet l := fun a hu hn => trial_wall a.1.1 hu hn

theorem sT_trialV : sT (5 * l) l (spot l) 1 (trialV l) = act (5 * l) (spot l) 1 (trial l) :=
  act_congr (spot l) 1 (emb_used _ fun _ _ => rfl)

/-- **A cheapest clog between walls at rest exists.** -/
theorem exists_rest_min : ∃ V ∈ restSet l, ∀ W ∈ restSet l, sT (5 * l) l (spot l) 1 V ≤ sT (5 * l) l (spot l) 1 W := by
  obtain ⟨V, hV, h⟩ := restSet_closed.isCompact.exists_isMinOn ⟨trialV l, trialV_rest⟩ (continuous_sT (l := l) (5 * l) (spot l) 1).continuousOn
  exact ⟨V, hV, fun W hW => h hW⟩

/-- **The price of the cheapest clog at rest.** -/
def restPrice (l : ℕ) [NeZero l] : ℝ := sInf (sT (5 * l) l (spot l) 1 '' restSet l)

theorem restPrice_attained : ∃ V ∈ restSet l, sT (5 * l) l (spot l) 1 V = restPrice l := by
  obtain ⟨V, hV, h⟩ := exists_rest_min (l := l)
  refine ⟨V, hV, le_antisymm (le_csInf ⟨_, V, hV, rfl⟩ ?_) (csInf_le ⟨0, ?_⟩ ⟨V, hV, rfl⟩)⟩
  · rintro _ ⟨W, hW, rfl⟩; exact h W hW
  · rintro _ ⟨W, -, rfl⟩; exact act_nonneg _ _ _ _

theorem restPrice_nonneg : 0 ≤ restPrice l := by
  obtain ⟨V, -, hV⟩ := restPrice_attained (l := l)
  rw [← hV]; exact act_nonneg _ _ _ _

theorem restPrice_le_trial : restPrice l ≤ act (5 * l) (spot l) 1 (trial l) := by
  rw [← sT_trialV]
  exact csInf_le ⟨0, by rintro _ ⟨W, -, rfl⟩; exact act_nonneg _ _ _ _⟩ ⟨trialV l, trialV_rest, rfl⟩

theorem restPrice_lt : restPrice l < 461 := restPrice_le_trial.trans_lt trial_cost

/-- **The string at the price of the cheapest clog at rest**: for every `ε > 0`, the share of the string on the block `l, l, 5l·n, 5l·m` is at
most `2 exp(−n m · m₀ e^{−(restPrice l + ε)β}/2)` at every `β ≥ β₀`. -/
theorem rest_area {ε : ℝ} (hε : 0 < ε) : ∃ m₀ β₀ : ℝ, 0 < m₀ ∧ 0 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (n m : ℕ) [NeZero n] [NeZero m],
    |evenT l n m β - oddT l n m β| ≤ 2 * exp (-(m₀ * exp (-((restPrice l + ε) * β)) * (n * m : ℕ) / 2)) * (evenT l n m β + oddT l n m β) := by
  obtain ⟨V, hV, hp⟩ := restPrice_attained (l := l)
  refine area_of_clog (F := emb V) (fun x i j μ hu hn => ?_) ?_
  · have hv : (i < 5 * l + 1 ∧ j < 5 * l + 1) ∧ (μ = 2 → i < 5 * l) ∧ (μ = 3 → j < 5 * l) :=
      ⟨⟨by have := hu.1; omega, by have := hu.2.1; omega⟩, hu.2.2.1, hu.2.2.2.1⟩
    have := emb_val V ⟨(x, ⟨i, hv.1.1⟩, ⟨j, hv.1.2⟩, μ), hv.2⟩
    rw [this]
    exact hV _ hu hn
  · show sT (5 * l) l (spot l) 1 V < restPrice l + ε
    rw [hp]; linarith

end RH.ThickClog

end

#print axioms RH.ThickClog.exists_rest_min
#print axioms RH.ThickClog.restPrice_lt
#print axioms RH.ThickClog.rest_area
