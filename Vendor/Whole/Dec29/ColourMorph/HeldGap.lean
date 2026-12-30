import Vendor.Whole.Dec29.ColourMorph.HeldBox

/-!
# The mass gap with one colour held, at every size

Tom, 2026-12-29: "Gap at every size. Prove reflection positivity with the colour held, turning one box into a true gap".

* `heldT N L β κ`: the operator of one time step of the `SU(N+1)` lattice on the slice `(ℤ/L)³` with one colour held. **`heldT_zero`**: at `κ = 0` it is the tree's transfer operator of `SU(N+1)`.
* `HeldGap N β κ δ L₁`: at every side `L ≥ L₁` every state off the vacuum decays at least like `e^{−δ}` a step. `uniformGap_of_held`: at `κ = 0` that is `UniformGap (N+1) β`.
* **`heldGap_of_box`**: one box of defect at most `u < 1/80` gives it, with `δ = −log(80u)/L₀`, by the criterion of `RH.OneBox` and `box_held`.
* **`gap_held`**: `SU(3)` with one colour held, `0 ≤ β ≤ 33/50`: there are `κ₀`, `δ > 0` and `L₁` with the gap `δ` at every `κ ≥ κ₀` and every side `L ≥ L₁`.
* **`gap_held_two`**: `SU(2)` with one colour held: the same at **every** `β ≥ 0`. `gap_of_block`: in general, from a small box of `SU(N)` at `β N/(N+1)`.

One `δ` and one `L₁` serve every `κ ≥ κ₀`. All three depend on `β`, and nothing is said about how.

**What it is not.** The gap of `SU(2)` or `SU(3)` themselves is at `κ = 0`, and `κ₀` is not shown to be small. With a colour held hard the links that move it are heavy for a plain reason, so at weak coupling this is the easy side of the path. Letting the colour go is open.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.ColourMorph

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.OneBox

-- an import makes the classical instances global; the slices are those of `RH.TransferOperator` by the instance of `Fin`
attribute [-instance] Classical.decEq Classical.propDecidable

/-- **One time step on `(ℤ/L)³` with one colour held.** -/
noncomputable def heldT (N L : ℕ) [NeZero L] (β κ : ℝ) : L2 (linkHaar (N + 1) (SliceSite L)) →L[ℝ] L2 (linkHaar (N + 1) (SliceSite L)) :=
  kerOp (linkHaar (N + 1) (SliceSite L)) (heldKernel N (fun i (x : SliceSite L) => sliceShift x i) β κ)

/-- **With nothing held it is the transfer operator of `SU(N+1)`.** -/
theorem heldT_zero (N L : ℕ) [NeZero L] (β : ℝ) : heldT N L β 0 = transfer (N + 1) L β := by
  unfold heldT; rw [heldKernel_zero]; rfl

/-- **A gap `δ` at every side `L ≥ L₁`** with one colour held. -/
def HeldGap (N : ℕ) (β κ δ : ℝ) (L₁ : ℕ) : Prop := ∀ (L : ℕ) [NeZero L], L₁ ≤ L → HasRatio (heldT N L β κ) (Real.exp (-δ))

/-- With nothing held it is the gap of `SU(N+1)`. -/
theorem uniformGap_of_held {N : ℕ} {β δ : ℝ} {L₁ : ℕ} (hδ : 0 < δ) (h : HeldGap N β 0 δ L₁) : UniformGap (N + 1) β :=
  ⟨δ, hδ, L₁, fun L _ hL => by rw [← heldT_zero]; exact h L hL⟩

/-- **One box gives the gap at every larger side.** -/
theorem heldGap_of_box {N : ℕ} {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 80) (hbox : morphDefect N β κ L₀ ≤ u) :
    HeldGap N β κ (-Real.log (80 * u) / L₀) (2 * L₀) := by
  intro L _ hL
  rw [morphDefect_eq] at hbox
  obtain ⟨k, hk⟩ := (box_held N hβ hκ).purity_cube hL₀ hu0.le hu.le (by linarith) hL
  set n := 2 ^ (k + 1) * L₀ with hn
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hn2 : 2 ≤ n := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  set K := heldKernel N (fun i (x : SliceSite L) => sliceShift x i) β κ with hK
  have hsymm := heldKernel_symm (N := N) (fun i (x : SliceSite L) => sliceShift x i) β κ
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (linkHaar (N + 1) (SliceSite L)) (K := K) hsymm
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h := heldKernel_nonneg (N := N) (fun i (x : SliceSite L) => sliceShift x i) hβ hκ (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hZ : ∀ m, 2 ≤ m → HasSum (fun i => lam i ^ m) (heldBox N β κ m L L L) := fun m hm => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← heldBox_cube N L β κ (j + 2)]
    exact hs j
  set r := Real.exp (-(-Real.log (80 * u) / L₀)) with hr
  have hx : r ^ n = (80 * u) ^ 2 ^ (k + 1) := by
    rw [hr, ← Real.exp_nat_mul, hn]
    push_cast
    rw [show (2 : ℝ) ^ (k + 1) * L₀ * -(-Real.log (80 * u) / L₀) = ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log (80 * u) by push_cast; field_simp,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [← hx] at hk
  have hx0 : 0 < r ^ n := pow_pos (Real.exp_pos _) n
  have hx1 : r ^ n ≤ 1 := by rw [hx]; exact pow_le_one₀ (by linarith) (by linarith)
  obtain ⟨i₀, h0, htop⟩ := exists_top hnn (by omega) (hZ n hn2) (hZ (2 * n) (by omega)) (heldZ_pos _ β κ) (u := 1 / 80 * r ^ n) (by linarith) hk
  refine hasRatio_of_eigenbasis e (kerOp_symm _ hsymm) he hnn h0 (Real.exp_pos _).le fun i hi => ?_
  refine le_of_pow_le_pow_left₀ (n := n) (by omega) (mul_nonneg (Real.exp_pos _).le h0.le) ?_
  rw [mul_pow]
  refine (htop i hi).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0.le n))
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **From a small box of `SU(N)` to a gap of `SU(N+1)` with one colour held**, one gap for every `κ ≥ κ₀` and every side `L ≥ L₁`. -/
theorem gap_of_block {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : SmallBox N (β * (N / (N + 1)))) :
    ∃ κ₀ δ : ℝ, 0 ≤ κ₀ ∧ 0 < δ ∧ ∃ L₁ : ℕ, ∀ κ, κ₀ ≤ κ → HeldGap N β κ δ L₁ := by
  obtain ⟨L₀, h2, hs⟩ := h
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hs (by norm_num : (0 : ℝ) < 1 / 80))
  have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
  obtain ⟨κ₁, hκ₁⟩ := eventually_atTop.1 ((defect_end N β L₀).eventually (gt_mem_nhds ((le_max_left _ _).trans_lt hu1)))
  have hL₀ : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  exact ⟨max κ₁ 0, -Real.log (80 * u) / L₀, le_max_right _ _, div_pos (neg_pos.2 (Real.log_neg (by linarith) (by linarith))) hL₀, 2 * L₀,
    fun κ hκ => heldGap_of_box hβ ((le_max_right _ _).trans hκ) h2 hu0 hu2 (hκ₁ κ ((le_max_left _ _).trans hκ)).le⟩

/-- **`SU(3)` with one colour held has a gap at every size for `0 ≤ β ≤ 33/50`.** -/
theorem gap_held {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 33 / 50) : ∃ κ₀ δ : ℝ, 0 ≤ κ₀ ∧ 0 < δ ∧ ∃ L₁ : ℕ, ∀ κ, κ₀ ≤ κ → HeldGap 2 β κ δ L₁ :=
  gap_of_block hβ (RH.PatchWide.smallBox_wide (by positivity) (by push_cast; linarith))

/-- **`SU(2)` with one colour held has a gap at every size and every coupling.** -/
theorem gap_held_two {β : ℝ} (hβ : 0 ≤ β) : ∃ κ₀ δ : ℝ, 0 ≤ κ₀ ∧ 0 < δ ∧ ∃ L₁ : ℕ, ∀ κ, κ₀ ≤ κ → HeldGap 1 β κ δ L₁ :=
  gap_of_block hβ ⟨2, le_rfl, by rw [defect_one]; norm_num⟩

end RH.ColourMorph

#print axioms RH.ColourMorph.heldT_zero
#print axioms RH.ColourMorph.gap_held
#print axioms RH.ColourMorph.gap_held_two
