import Vendor.Whole.Dec25.BareCoupling.GeometricShift
import Vendor.Whole.Dec23.CubeGlue.TetracodeRoots

/-!
# The strong coupling as colour traded between nodes

Tom, 2026-12-25: "the strong is coupling between colours nodes/blackhole flipping exchanging colours", "color charge", "yeah like quarks
are lower dimension compressed in a colour gauge field, or miller plane of the time crystal and they have to excahnge to bind".

The pull between two colour charges is `½ (swap − 1/N)`, the swap of their colours less its mean (Fierz's form of `∑ Tᵃ ⊗ Tᵃ`,
cited). It has two parts: `trade`, where the two nodes have different colours and exchange them, and `stay`, where each keeps its own.

* **`meson`**: a charge and its anticharge, neutral together, for every `N`: `trade` gives `−(N − 1)/2`, `stay` gives
  `−(N − 1)/(2N)`, together `−(N² − 1)/(2N)`.
* **`baryon_pair`**, **`baryon_node`**: three charges that are antisymmetric together, the neutral triple: each pair gives `−2/3`,
  of which `−½` is trade, and each node gives `−4/3` with the other two.
  So the `4/3` in the strong coupling of `BareCoupling.lean` is the colour a node trades and keeps in a neutral cluster, of two nodes
  or of three.
* **`no_trade_too_strong`**: with `stay` alone, `1/3`, the bare inverse coupling at the prime `3` is below `15`; `strong_bare` has it
  above `58`. A quark that does not exchange does not give the strong coupling.
* **`trade_share`**: the traded part is `N/(N + 1)` of the whole. **`trade_share_iff`**: it is the share `4N/(N + 1)²` of a wave that
  crosses the step at `N` (`exp_neg_two_tension`) exactly at `N = 3`. Both are `3/4`.
* `quark_plane`: the three quark letters of `RH.ColourGlue.states 1` add to zero, and the antiquark letters are their negatives. They lie
  in one plane of the face-centred cubic lattice, coordinate sum `0` (`RH.TwinObjects.letters_colour`).

**What is not here.** The value of the strong coupling does not change: this says where its `4/3` comes from. That a node is a black hole
is not used. `trade_share_iff` is the same coincidence as `casimir_eq_iff`, not a second one.

**Is it trivial?** The colour algebra is the standard one, in three variables. What it adds to the tree is the split into trade and
stay, and that the prime-`3` step has the same split for three colours only.
-/

set_option autoImplicit false

namespace RH.BareCoupling

open Real

variable {N : ℕ}

/-- The part of the pull between two charges in which they exchange different colours. -/
noncomputable def trade (ψ : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ := if i = j then 0 else ψ j i / 2

/-- The part in which each keeps its colour. -/
noncomputable def stay (ψ : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ := (if i = j then ψ i j / 2 else 0) - ψ i j / (2 * N)

/-- Together they are half of the swap less `1/N`. -/
theorem trade_add_stay (ψ : Fin N → Fin N → ℝ) (i j : Fin N) :
    trade ψ i j + stay ψ i j = (ψ j i - ψ i j / N) / 2 := by
  unfold trade stay
  split_ifs with h
  · subst h; ring
  · ring

/-- Trade between a charge and an anticharge: the pair of one colour becomes the pair of another. -/
noncomputable def tradeAnti (ψ : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  if i = j then -(∑ k ∈ Finset.univ.erase i, ψ k k) / 2 else 0

/-- The part between a charge and an anticharge in which each keeps its colour. -/
noncomputable def stayAnti (ψ : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ := (if i = j then -ψ i i / 2 else 0) + ψ i j / (2 * N)

/-- **A charge and its anticharge, neutral together.** -/
theorem meson (hN : 0 < N) (i j : Fin N) :
    let ψ : Fin N → Fin N → ℝ := fun a b => if a = b then 1 else 0
    tradeAnti ψ i j = -(((N : ℝ) - 1) / 2) * ψ i j ∧ stayAnti ψ i j = -(((N : ℝ) - 1) / (2 * N)) * ψ i j ∧
      tradeAnti ψ i j + stayAnti ψ i j = -(((N : ℝ) ^ 2 - 1) / (2 * N)) * ψ i j := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs : (∑ k ∈ Finset.univ.erase i, (if k = k then (1 : ℝ) else 0)) = N - 1 := by
    simp only [if_true, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hN, Nat.cast_one]
  have h1 : tradeAnti (fun a b : Fin N => if a = b then (1 : ℝ) else 0) i j =
      -(((N : ℝ) - 1) / 2) * (if i = j then 1 else 0) := by
    unfold tradeAnti; rw [hs]; split_ifs <;> ring
  have h2 : stayAnti (fun a b : Fin N => if a = b then (1 : ℝ) else 0) i j =
      -(((N : ℝ) - 1) / (2 * N)) * (if i = j then 1 else 0) := by
    unfold stayAnti
    by_cases h : i = j
    · subst h; simp only [if_true]; field_simp; ring
    · simp only [if_neg h]; ring
  refine ⟨h1, h2, ?_⟩
  simp only [h1, h2]
  field_simp
  ring

/-- **In a neutral triple each pair gives `−2/3`: `−½` by trade and `−1/6` by staying.** -/
theorem baryon_pair {ψ : Fin 3 → Fin 3 → ℝ} (h : ∀ i j, ψ j i = -ψ i j) (i j : Fin 3) :
    trade ψ i j = -(1 / 2) * ψ i j ∧ stay ψ i j = -(1 / 6) * ψ i j ∧ trade ψ i j + stay ψ i j = -(2 / 3) * ψ i j := by
  have h1 : trade ψ i j = -(1 / 2) * ψ i j := by
    unfold trade; split_ifs with e
    · subst e; have := h i i; linarith
    · rw [h i j]; ring
  have h2 : stay ψ i j = -(1 / 6) * ψ i j := by
    unfold stay; split_ifs with e
    · subst e; have := h i i; push_cast; linarith
    · push_cast; ring
  exact ⟨h1, h2, by rw [h1, h2]; ring⟩

/-- **In a neutral triple each node gives `−4/3` with the other two**, the same as in a neutral pair. -/
theorem baryon_node {ψ : Fin 3 → Fin 3 → Fin 3 → ℝ} (h12 : ∀ i j k, ψ j i k = -ψ i j k) (h13 : ∀ i j k, ψ k j i = -ψ i j k)
    (i j k : Fin 3) :
    (trade (fun a b => ψ a b k) i j + stay (fun a b => ψ a b k) i j) +
      (trade (fun a c => ψ a j c) i k + stay (fun a c => ψ a j c) i k) = -(4 / 3) * ψ i j k := by
  rw [(baryon_pair (fun a b => h12 a b k) i j).2.2, (baryon_pair (fun a c => h13 a j c) i k).2.2]
  ring

/-- **A quark that keeps its colour does not give the strong coupling.** -/
theorem no_trade_too_strong : bareInv (1 / 3) 3 < 15 ∧ 58 < bareInv (1 / 3 + 1) 3 := by
  obtain ⟨h1, h2⟩ := strong_bare
  have e : bareInv (1 / 3) 3 = bareInv (4 / 3) 3 / 4 := by unfold bareInv; ring
  refine ⟨by rw [e]; linarith, by rw [show (1 / 3 + 1 : ℝ) = 4 / 3 by norm_num]; exact h1⟩

/-- **The traded share of a neutral pair is `N/(N + 1)`.** -/
theorem trade_share {n : ℝ} (hn : 1 < n) : (n - 1) / 2 / ((n ^ 2 - 1) / (2 * n)) = n / (n + 1) := by
  have h0 : n - 1 ≠ 0 := by linarith
  have h1 : n + 1 ≠ 0 := by linarith
  have h2 : n ≠ 0 := by linarith
  rw [show n ^ 2 - 1 = (n - 1) * (n + 1) by ring]
  field_simp

/-- **It is the share that crosses the step at `N` for three colours only.** -/
theorem trade_share_iff {n : ℝ} (hn : 0 < n) : n / (n + 1) = 4 * n / (n + 1) ^ 2 ↔ n = 3 := by
  have h1 : n + 1 ≠ 0 := by linarith
  rw [div_eq_div_iff h1 (by positivity)]
  constructor
  · intro h
    have h2 : n * (n + 1) * (n - 3) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (by positivity)
    · linarith
  · rintro rfl; norm_num

/-- The three quark letters add to zero, and the antiquark letters are their negatives. -/
theorem quark_plane : (RH.ColourGlue.states 1).card = 3 ∧ ∑ z ∈ RH.ColourGlue.states 1, z = 0 ∧
    RH.ColourGlue.states 2 = (RH.ColourGlue.states 1).image fun z => -z := by
  decide +kernel

end RH.BareCoupling

#print axioms RH.BareCoupling.meson
#print axioms RH.BareCoupling.baryon_node
#print axioms RH.BareCoupling.no_trade_too_strong
#print axioms RH.BareCoupling.trade_share_iff
#print axioms RH.BareCoupling.quark_plane
