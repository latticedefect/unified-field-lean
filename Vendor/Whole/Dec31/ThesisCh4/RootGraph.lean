import Mathlib
import Vendor.Whole.Nov01.E8Theta
import Vendor.Whole.Dec31.ThesisCh4.Leftovers
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 4 (September text), §4.1.8b: the E₈ root graph and the 240 = 15 × 16 partition, structurally

From `docs/thesis_ch4_substrate_september_2026-09-25.md` §4.1.8b (items 42, 43 of the chapter 4 list; chapter 6 items
103–104 ask the same). On the tree's roots `RH.Thesis.PackingE8.e8RootsDbl` (doubled coordinates: `x = 2v`, so the
true inner product is `dd x y / 4`) and the tree's second moment `Leftovers.e8_second_moment` (`Σ β βᵀ = 240 I`, i.e.
`60 I` in true units).

**No pair enumeration.** Nothing here runs over the `240 × 240` pairs (the tree's `RH.GluedGenus.e8_inner_counts_vendored`
does, by kernel enumeration). The proof is structural:

* **Integrality** (`dot_dvd`): the doubled E₈ lattice is `{x : all x_i of one parity, Σ x_i ≡ 0 (mod 4)}`, and
  `x_i y_i = (x_i − p)(y_i − q) + q x_i + p y_i − pq` shows `4 ∣ x · y` for any two such vectors: the true inner products
  are integers. With `|x|² = |y|² = 8`, `16 ∓ 2 x·y = |x ∓ y|² ≥ 0` (`dot_bound`), so the true inner product of two roots is
  one of `2, 1, 0, −1, −2`, and `±2` only at `y = ±x` (`dot_values`).
* **The counting lemma** (`split_sq`, `split_vec`): for any set `S` of roots closed under `x ↦ −x` with `Σ_{γ∈S} γγᵀ = cI`,
  and any root `α`, the inner products of `α` with `S` satisfy `64(#α + #(−α)) + 32·N₁ = 8c` and
  `8(#α + #(−α))α + 8·Σ_{γ·α=1} γ = cα`, where `N₁ = #{γ ∈ S : α·γ = 1}` and `#α ∈ {0, 1}` says whether `α ∈ S`.
* **The root graph** (item 42): with `S` all roots (`c = 240`): **56 neighbours** (`neighbours_card`) and **`Σ_{γ·α=1} γ = 28α`**
  (`neighbours_sum`), so `AX = 28X`, `L = 56I − A` has `L𝟏 = 0`, `LX = 28X`, and `XᵀL²X = 784·60 I = 47040 I`; `XᵀX = 60I`,
  `Xᵀ𝟏 = 0` (`root_field`).
* **The partition** (item 43): the 240 roots are 15 **orthogonal frames** of 16 (`blockOf`): 7 frames of shape
  `(±1, ±1, 0⁶)` from the 1-factorisation of `K₈` (`{∞, k} ∪ {k ± t}` on `ℤ/7 ∪ {∞}`), and 8 frames of shape `(±½)⁸`, the
  cosets of the extended Hamming code `[8, 4, 4]` (the sign patterns with one syndrome). Each block has `Σ γγᵀ = 16 I`
  (`block_moment`, one linear kernel sum per block) and is closed under negation. The counting lemma with `c = 16` gives
  at once: **no edge inside a block** (`block_independent`), **exactly 4 neighbours of every root in every other block**
  (`other_block_neighbours`), so `CAZ = 4(J − I)` (`block_quotient`), and `CX = 0` (`block_average_kills_field`).
* **8 + 8 in the two shells** (`frame_shell_split`): for any symmetric real `P` of trace 4 whose quadratic form takes on
  the roots only the two values `4(1 ± s)`, `s ≠ 0` (the fold projector: `1 ± 1/√5` in true units), each block has 8 roots
  in each shell, because `Σ_{γ∈block} γᵀPγ = tr(P · 16 I) = 64`. Every orthogonal frame splits evenly; nothing about the
  particular partition is used.

**What it teaches.** The chapter's "verified by greedy assignment" partition is forced structure: E₈'s 120 root lines
fall into 15 orthonormal frames, and the tight-frame identity `Σ ββᵀ = 60 I` — on the whole root system and on each frame —
does all the counting: the 56, the 28 of `AX = 28X`, the 4 of `CAZ = 4(J − I)`, the independence and the 8 + 8. The
quotient `4(J − I)` is a complete graph, not `B₂(167)`: the chapter's withdrawal of "the Brandt matrix is this coarsening"
is a theorem for every frame partition, since the quotient carries no information beyond the frame property.
-/

set_option autoImplicit false

namespace RH.ThesisCh4.RootGraph

open Finset Matrix RH.Thesis.PackingE8

/-- The doubled inner product (`4 ×` the true one). -/
def dd (x y : Fin 8 → ℤ) : ℤ := ∑ i, x i * y i

theorem dd_neg (x y : Fin 8 → ℤ) : dd x (-y) = -dd x y := by simp [dd, Finset.sum_neg_distrib]

theorem dd_self (x : Fin 8 → ℤ) : dd x x = ∑ i, x i ^ 2 := by simp [dd, sq]

/-! ## Integrality and the five inner products -/

theorem mem_R {x : Fin 8 → ℤ} : x ∈ e8RootsDbl ↔ InE8 x ∧ ∑ i, x i ^ 2 = 8 := by
  simp only [e8RootsDbl, Finset.mem_union, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
  · rintro ⟨h1, h2⟩
    have hb : ∀ i, x i ^ 2 ≤ 8 := fun i => by
      rw [← h2]
      exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hb2 : ∀ i, -2 ≤ x i ∧ x i ≤ 2 := fun i => by constructor <;> nlinarith [hb i]
    have hpar := h1.1
    rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
    · left
      refine ⟨fun i => ?_, h1, h2⟩
      have := hpar i; have := hb2 i; omega
    · right
      refine ⟨fun i => ?_, h1, h2⟩
      have := hpar i; have := hb2 i; omega

/-- The roots are closed under `x ↦ −x`. -/
theorem neg_mem {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) : -x ∈ e8RootsDbl := by
  rw [mem_R] at *
  obtain ⟨⟨hp, hs⟩, hn⟩ := hx
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · have := hp i; simp only [Pi.neg_apply]; omega
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega
  · simpa using hn

/-- **E₈ is integral**: `4 ∣ x·y` for any two vectors of the doubled lattice. -/
theorem dot_dvd {x y : Fin 8 → ℤ} (hx : InE8 x) (hy : InE8 y) : 4 ∣ dd x y := by
  obtain ⟨hxp, hxs⟩ := hx; obtain ⟨hyp, hys⟩ := hy
  have e : ∀ i, x i * y i = (x i - x 0 % 2) * (y i - y 0 % 2) + (y 0 % 2) * x i + (x 0 % 2) * y i
      - (x 0 % 2) * (y 0 % 2) := fun i => by ring
  have h1 : (4:ℤ) ∣ ∑ i, (x i - x 0 % 2) * (y i - y 0 % 2) := Finset.dvd_sum fun i _ => by
    have a := hxp i; have b := hyp i
    obtain ⟨u, hu⟩ : (2:ℤ) ∣ x i - x 0 % 2 := by omega
    obtain ⟨v, hv⟩ : (2:ℤ) ∣ y i - y 0 % 2 := by omega
    exact ⟨u * v, by rw [hu, hv]; ring⟩
  have hd : dd x y = ∑ i, (x i - x 0 % 2) * (y i - y 0 % 2) + (y 0 % 2) * ∑ i, x i + (x 0 % 2) * ∑ i, y i
      - 8 * ((x 0 % 2) * (y 0 % 2)) := by
    simp only [dd, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [hd]
  obtain ⟨k, hk⟩ := h1
  rw [hk]
  rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0 <;>
  rcases Int.emod_two_eq_zero_or_one (y 0) with h0' | h0' <;>
  · rw [h0, h0']; omega

theorem dot_bound {x y : Fin 8 → ℤ} (hx : ∑ i, x i ^ 2 = 8) (hy : ∑ i, y i ^ 2 = 8) :
    16 - 2 * dd x y = ∑ i, (x i - y i) ^ 2 ∧ 16 + 2 * dd x y = ∑ i, (x i + y i) ^ 2 := by
  constructor
  · have : ∑ i, (x i - y i) ^ 2 = ∑ i, x i ^ 2 + ∑ i, y i ^ 2 - 2 * dd x y := by
      simp only [dd, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hx, hy]; ring
  · have : ∑ i, (x i + y i) ^ 2 = ∑ i, x i ^ 2 + ∑ i, y i ^ 2 + 2 * dd x y := by
      simp only [dd, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hx, hy]; ring

theorem sum_sq_eq_zero {z : Fin 8 → ℤ} (h : ∑ i, z i ^ 2 = 0) : z = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z j))).mp h i (Finset.mem_univ i)
  simpa using this

/-- **The five inner products**: two roots meet at (doubled) `8, 4, 0, −4, −8`, and at `±8` only when `y = ±x`. -/
theorem dot_values {x y : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) (hy : y ∈ e8RootsDbl) :
    (dd x y = 8 ∨ dd x y = 4 ∨ dd x y = 0 ∨ dd x y = -4 ∨ dd x y = -8) ∧
      (dd x y = 8 ↔ y = x) ∧ (dd x y = -8 ↔ y = -x) := by
  rw [mem_R] at hx hy
  obtain ⟨h1, h2⟩ := dot_bound hx.2 hy.2
  have hd := dot_dvd hx.1 hy.1
  have p1 : 0 ≤ ∑ i, (x i - y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have p2 : 0 ≤ ∑ i, (x i + y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨by omega, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : x - y = 0 := sum_sq_eq_zero (by simpa using (show ∑ i, (x i - y i) ^ 2 = 0 by omega))
    exact (sub_eq_zero.mp this).symm
  · subst h; rw [dd_self]; exact hx.2
  · have : x + y = 0 := sum_sq_eq_zero (by simpa using (show ∑ i, (x i + y i) ^ 2 = 0 by omega))
    exact eq_neg_of_add_eq_zero_right this
  · subst h; rw [dd_neg, dd_self]; rw [hx.2]

/-! ## The counting lemma, for any negation-closed tight frame of roots -/

/-- Summing over a negation-closed set is summing over the negatives. -/
theorem sum_neg_invariant {S : Finset (Fin 8 → ℤ)} (hS : ∀ γ ∈ S, -γ ∈ S) {M : Type*} [AddCommMonoid M]
    (f : (Fin 8 → ℤ) → M) : ∑ γ ∈ S, f γ = ∑ γ ∈ S, f (-γ) :=
  Finset.sum_nbij' (fun γ => -γ) (fun γ => -γ) (fun γ h => hS γ h) (fun γ h => hS γ h)
    (fun γ _ => neg_neg γ) (fun γ _ => neg_neg γ) (fun γ _ => by simp)

section Counting

variable {S : Finset (Fin 8 → ℤ)} (hSR : S ⊆ e8RootsDbl) (hS : ∀ γ ∈ S, -γ ∈ S) {c : ℤ}
  (hc : ∀ i j : Fin 8, ∑ γ ∈ S, γ i * γ j = if i = j then c else 0) {α : Fin 8 → ℤ} (hα : α ∈ e8RootsDbl)

include hc in
theorem frame_vec (j : Fin 8) : ∑ γ ∈ S, dd α γ * γ j = c * α j := by
  simp only [dd, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hc]
  simp [mul_comm]

include hc hα in
theorem frame_sq : ∑ γ ∈ S, dd α γ ^ 2 = 8 * c := by
  have h8 := (mem_R.mp hα).2
  calc ∑ γ ∈ S, dd α γ ^ 2 = ∑ j, α j * ∑ γ ∈ S, dd α γ * γ j := by
        simp only [sq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        simp only [dd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, c * α j ^ 2 := by simp_rw [frame_vec hc]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 8 * c := by rw [← Finset.mul_sum, h8]; ring

/-- The number of `γ ∈ S` at (doubled) inner product `k` with `α`. -/
def cnt (S : Finset (Fin 8 → ℤ)) (α : Fin 8 → ℤ) (k : ℤ) : ℕ := (S.filter fun γ => dd α γ = k).card

/-- The sum of the `γ ∈ S` at inner product `k` with `α`. -/
def vsum (S : Finset (Fin 8 → ℤ)) (α : Fin 8 → ℤ) (k : ℤ) (j : Fin 8) : ℤ :=
  ∑ γ ∈ S.filter (fun γ => dd α γ = k), γ j

include hS in
theorem cnt_neg4 : cnt S α (-4) = cnt S α 4 := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter, sum_neg_invariant hS]
  simp only [dd_neg, neg_inj]

include hS in
theorem vsum_neg4 (j : Fin 8) : vsum S α (-4) j = -vsum S α 4 j := by
  unfold vsum
  rw [Finset.sum_filter, Finset.sum_filter, sum_neg_invariant hS, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [dd_neg, neg_inj, Pi.neg_apply]
  split_ifs <;> simp

include hSR hα in
theorem cnt_8 : cnt S α 8 = if α ∈ S then 1 else 0 := by
  unfold cnt
  have : S.filter (fun γ => dd α γ = 8) = S.filter (fun γ => γ = α) :=
    Finset.filter_congr fun γ h => (dot_values hα (hSR h)).2.1
  rw [this, Finset.filter_eq']
  split_ifs <;> simp

include hSR hα in
theorem cnt_m8 : cnt S α (-8) = if -α ∈ S then 1 else 0 := by
  unfold cnt
  have : S.filter (fun γ => dd α γ = -8) = S.filter (fun γ => γ = -α) :=
    Finset.filter_congr fun γ h => (dot_values hα (hSR h)).2.2
  rw [this, Finset.filter_eq']
  split_ifs <;> simp

include hSR hα in
theorem vsum_8 (j : Fin 8) : vsum S α 8 j = (if α ∈ S then 1 else 0) * α j := by
  unfold vsum
  have : S.filter (fun γ => dd α γ = 8) = S.filter (fun γ => γ = α) :=
    Finset.filter_congr fun γ h => (dot_values hα (hSR h)).2.1
  rw [this, Finset.filter_eq']
  split_ifs <;> simp

include hSR hα in
theorem vsum_m8 (j : Fin 8) : vsum S α (-8) j = -((if -α ∈ S then 1 else 0) * α j) := by
  unfold vsum
  have : S.filter (fun γ => dd α γ = -8) = S.filter (fun γ => γ = -α) :=
    Finset.filter_congr fun γ h => (dot_values hα (hSR h)).2.2
  rw [this, Finset.filter_eq']
  split_ifs <;> simp

include hSR hα in
/-- Every sum over `S` of a function of the inner product splits over the five values. -/
theorem split_sum {M : Type*} [AddCommGroup M] (F : ℤ → (Fin 8 → ℤ) → M) :
    ∑ γ ∈ S, F (dd α γ) γ = ∑ k ∈ ({8, 4, 0, -4, -8} : Finset ℤ), ∑ γ ∈ S.filter (fun γ => dd α γ = k), F k γ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ => dd α γ) (t := ({8, 4, 0, -4, -8} : Finset ℤ))]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ hγ => ?_
    rw [(Finset.mem_filter.mp hγ).2]
  · intro γ hγ
    rcases (dot_values hα (hSR hγ)).1 with h | h | h | h | h <;> simp [h]

include hSR hS hc hα in
/-- **The counting lemma, squares**: `64(#α + #(−α)) + 32 N₁ = 8c`. -/
theorem split_sq :
    64 * ((if α ∈ S then 1 else 0) + (if -α ∈ S then 1 else 0)) + 32 * (cnt S α 4 : ℤ) = 8 * c := by
  rw [← frame_sq hc hα, split_sum hSR hα (fun k _ => k ^ 2)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h8 := cnt_8 hSR hα; have hm8 := cnt_m8 hSR hα; have h4 := cnt_neg4 hS (α := α)
  unfold cnt at h8 hm8 h4 ⊢
  rw [h8, hm8, h4]
  split_ifs <;> push_cast <;> ring

include hSR hS hc hα in
/-- **The counting lemma, vectors**: `8(#α + #(−α))α + 8 Σ_{γ·α = 1} γ = cα`. -/
theorem split_vec (j : Fin 8) :
    8 * ((if α ∈ S then 1 else 0) + (if -α ∈ S then 1 else 0)) * α j + 8 * vsum S α 4 j = c * α j := by
  rw [← frame_vec hc, split_sum hSR hα (fun k γ => k * γ j)]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h8 := vsum_8 hSR hα j; have hm8 := vsum_m8 hSR hα j; have h4 := vsum_neg4 hS (α := α) j
  unfold vsum at h8 hm8 h4 ⊢
  rw [h8, hm8, h4]
  ring

end Counting

/-! ## Item 42: the root graph -/

/-- **Each root has 56 neighbours** (true inner product 1), from the second moment alone. -/
theorem neighbours_card {α : Fin 8 → ℤ} (hα : α ∈ e8RootsDbl) : cnt e8RootsDbl α 4 = 56 := by
  have h := split_sq (S := e8RootsDbl) (fun _ h => h) (fun _ h => neg_mem h) RH.ThesisCh4.Leftovers.e8_second_moment hα
  rw [if_pos hα, if_pos (neg_mem hα)] at h
  omega

/-- **The neighbours of a root sum to 28 times it.** -/
theorem neighbours_sum {α : Fin 8 → ℤ} (hα : α ∈ e8RootsDbl) (j : Fin 8) : vsum e8RootsDbl α 4 j = 28 * α j := by
  have h := split_vec (S := e8RootsDbl) (fun _ h => h) (fun _ h => neg_mem h) RH.ThesisCh4.Leftovers.e8_second_moment
    hα j
  rw [if_pos hα, if_pos (neg_mem hα)] at h
  linarith

/-- The roots sum to zero (coordinate by coordinate). -/
theorem roots_sum_zero (j : Fin 8) : ∑ γ ∈ e8RootsDbl, γ j = 0 := by
  have h := sum_neg_invariant (S := e8RootsDbl) (fun _ h => neg_mem h) (fun γ => γ j)
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at h
  linarith

/-- The 240 roots as an index type. -/
abbrev Root := {x // x ∈ e8RootsDbl}

/-- The root field `X` (`240 × 8`, true coordinates: rows are the roots). -/
def X : Matrix Root (Fin 8) ℚ := fun β i => (β.1 i : ℚ) / 2

/-- The root adjacency `A_{rs} = 1` when `r · s = 1`. -/
def A : Matrix Root Root ℚ := fun β γ => if dd β.1 γ.1 = 4 then 1 else 0

/-- The graph Laplacian `L = 56 I − A`. -/
def Lap : Matrix Root Root ℚ := (56 : ℚ) • 1 - A

theorem A_row (β : Root) : ∑ γ : Root, A β γ = 56 := by
  have h := neighbours_card β.2
  unfold cnt at h
  simp only [A]
  rw [Finset.sum_coe_sort e8RootsDbl (fun γ => if dd β.1 γ = 4 then (1 : ℚ) else 0), Finset.sum_boole, h]
  norm_num

theorem A_mul_X : A * X = (28 : ℚ) • X := by
  ext β i
  have h := neighbours_sum β.2 i
  unfold vsum at h
  simp only [Matrix.mul_apply, A, X, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_coe_sort e8RootsDbl (fun γ => if dd β.1 γ = 4 then ((γ i : ℤ) : ℚ) / 2 else 0),
    ← Finset.sum_filter, ← Finset.sum_div, ← Int.cast_sum, h]
  push_cast; ring

/-- **Item 42, the root field**: `XᵀX = 60 I`, `A𝟏 = 56·𝟏`, `AX = 28X`, `L𝟏 = 0`, `Xᵀ𝟏 = 0`, `LX = 28X`,
`XᵀL²X = 47040 I`. -/
theorem root_field :
    Xᵀ * X = (60 : ℚ) • 1 ∧ A *ᵥ (fun _ => 1) = (fun _ => 56) ∧ A * X = (28 : ℚ) • X ∧
      Lap *ᵥ (fun _ => 1) = 0 ∧ Xᵀ *ᵥ (fun _ => 1) = 0 ∧ Lap * X = (28 : ℚ) • X ∧
      Xᵀ * (Lap * Lap) * X = (47040 : ℚ) • 1 := by
  have hXX : Xᵀ * X = (60 : ℚ) • 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_coe_sort e8RootsDbl (fun γ => ((γ i : ℤ) : ℚ) / 2 * (((γ j : ℤ) : ℚ) / 2))]
    have h := RH.ThesisCh4.Leftovers.e8_second_moment i j
    have : ∑ γ ∈ e8RootsDbl, ((γ i : ℤ) : ℚ) / 2 * (((γ j : ℤ) : ℚ) / 2) =
        ((∑ γ ∈ e8RootsDbl, γ i * γ j : ℤ) : ℚ) / 4 := by
      push_cast; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, h]; split_ifs <;> norm_num
  have hA1 : A *ᵥ (fun _ => (1 : ℚ)) = (fun _ => 56) := by
    funext β; simp only [Matrix.mulVec, dotProduct, mul_one]; exact A_row β
  have hLX : Lap * X = (28 : ℚ) • X := by
    rw [Lap, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, A_mul_X, ← sub_smul]; norm_num
  refine ⟨hXX, hA1, A_mul_X, ?_, ?_, hLX, ?_⟩
  · rw [Lap, Matrix.sub_mulVec, hA1]; funext β; simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  · funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, X, mul_one, Pi.zero_apply]
    rw [Finset.sum_coe_sort e8RootsDbl (fun γ => ((γ i : ℤ) : ℚ) / 2), ← Finset.sum_div, ← Int.cast_sum,
      roots_sum_zero]
    simp
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, hLX, Matrix.mul_smul, hLX, Matrix.mul_smul, Matrix.mul_smul, hXX,
      smul_smul, smul_smul]
    norm_num

/-! ## Item 43: the fifteen orthogonal frames -/

/-- The frame of a root: the seven `(±1, ±1, 0⁶)` frames are the perfect matchings `{∞, k} ∪ {k + t, k − t}` of `K₈`
(`∞ = 7`, pairs inside `ℤ/7` labelled by `k = 4(i + j) mod 7`); the eight `(±½)⁸` frames are `7 +` the Hamming syndrome
`⊕_{x_i = −1} i ∈ 𝔽₂³` of the sign pattern. -/
def blockN (x : Fin 8 → ℤ) : ℕ :=
  if x 0 % 2 = 0 then
    let s := ∑ i : Fin 7, if x i.castSucc ≠ 0 then (i : ℕ) else 0
    if x 7 ≠ 0 then s % 7 else (4 * s) % 7
  else
    let b : ℕ → ℕ := fun m => (∑ i : Fin 8, if x i = -1 then ((i : ℕ) / 2 ^ m) % 2 else 0) % 2
    7 + b 0 + 2 * b 1 + 4 * b 2

def blockOf (x : Fin 8 → ℤ) : Fin 15 := ⟨blockN x % 15, Nat.mod_lt _ (by norm_num)⟩

/-! The fifteen frames as explicit lists (the roots with `blockOf = k`, listed so that no check runs over all 240). -/

def blkList0 : List (Fin 8 → ℤ) := [![-2, 0, 0, 0, 0, 0, 0, -2], ![-2, 0, 0, 0, 0, 0, 0, 2], ![0, -2, 0, 0, 0, 0, -2, 0], ![0, -2, 0, 0, 0, 0, 2, 0], ![0, 0, -2, 0, 0, -2, 0, 0], ![0, 0, -2, 0, 0, 2, 0, 0], ![0, 0, 0, -2, -2, 0, 0, 0], ![0, 0, 0, -2, 2, 0, 0, 0], ![0, 0, 0, 2, -2, 0, 0, 0], ![0, 0, 0, 2, 2, 0, 0, 0], ![0, 0, 2, 0, 0, -2, 0, 0], ![0, 0, 2, 0, 0, 2, 0, 0], ![0, 2, 0, 0, 0, 0, -2, 0], ![0, 2, 0, 0, 0, 0, 2, 0], ![2, 0, 0, 0, 0, 0, 0, -2], ![2, 0, 0, 0, 0, 0, 0, 2]]

def blkList1 : List (Fin 8 → ℤ) := [![-2, 0, -2, 0, 0, 0, 0, 0], ![-2, 0, 2, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 0, 0, -2], ![0, -2, 0, 0, 0, 0, 0, 2], ![0, 0, 0, -2, 0, 0, -2, 0], ![0, 0, 0, -2, 0, 0, 2, 0], ![0, 0, 0, 0, -2, -2, 0, 0], ![0, 0, 0, 0, -2, 2, 0, 0], ![0, 0, 0, 0, 2, -2, 0, 0], ![0, 0, 0, 0, 2, 2, 0, 0], ![0, 0, 0, 2, 0, 0, -2, 0], ![0, 0, 0, 2, 0, 0, 2, 0], ![0, 2, 0, 0, 0, 0, 0, -2], ![0, 2, 0, 0, 0, 0, 0, 2], ![2, 0, -2, 0, 0, 0, 0, 0], ![2, 0, 2, 0, 0, 0, 0, 0]]

def blkList2 : List (Fin 8 → ℤ) := [![-2, 0, 0, 0, -2, 0, 0, 0], ![-2, 0, 0, 0, 2, 0, 0, 0], ![0, -2, 0, -2, 0, 0, 0, 0], ![0, -2, 0, 2, 0, 0, 0, 0], ![0, 0, -2, 0, 0, 0, 0, -2], ![0, 0, -2, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, -2, -2, 0], ![0, 0, 0, 0, 0, -2, 2, 0], ![0, 0, 0, 0, 0, 2, -2, 0], ![0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 2, 0, 0, 0, 0, -2], ![0, 0, 2, 0, 0, 0, 0, 2], ![0, 2, 0, -2, 0, 0, 0, 0], ![0, 2, 0, 2, 0, 0, 0, 0], ![2, 0, 0, 0, -2, 0, 0, 0], ![2, 0, 0, 0, 2, 0, 0, 0]]

def blkList3 : List (Fin 8 → ℤ) := [![-2, 0, 0, 0, 0, 0, -2, 0], ![-2, 0, 0, 0, 0, 0, 2, 0], ![0, -2, 0, 0, 0, -2, 0, 0], ![0, -2, 0, 0, 0, 2, 0, 0], ![0, 0, -2, 0, -2, 0, 0, 0], ![0, 0, -2, 0, 2, 0, 0, 0], ![0, 0, 0, -2, 0, 0, 0, -2], ![0, 0, 0, -2, 0, 0, 0, 2], ![0, 0, 0, 2, 0, 0, 0, -2], ![0, 0, 0, 2, 0, 0, 0, 2], ![0, 0, 2, 0, -2, 0, 0, 0], ![0, 0, 2, 0, 2, 0, 0, 0], ![0, 2, 0, 0, 0, -2, 0, 0], ![0, 2, 0, 0, 0, 2, 0, 0], ![2, 0, 0, 0, 0, 0, -2, 0], ![2, 0, 0, 0, 0, 0, 2, 0]]

def blkList4 : List (Fin 8 → ℤ) := [![-2, -2, 0, 0, 0, 0, 0, 0], ![-2, 2, 0, 0, 0, 0, 0, 0], ![0, 0, -2, 0, 0, 0, -2, 0], ![0, 0, -2, 0, 0, 0, 2, 0], ![0, 0, 0, -2, 0, -2, 0, 0], ![0, 0, 0, -2, 0, 2, 0, 0], ![0, 0, 0, 0, -2, 0, 0, -2], ![0, 0, 0, 0, -2, 0, 0, 2], ![0, 0, 0, 0, 2, 0, 0, -2], ![0, 0, 0, 0, 2, 0, 0, 2], ![0, 0, 0, 2, 0, -2, 0, 0], ![0, 0, 0, 2, 0, 2, 0, 0], ![0, 0, 2, 0, 0, 0, -2, 0], ![0, 0, 2, 0, 0, 0, 2, 0], ![2, -2, 0, 0, 0, 0, 0, 0], ![2, 2, 0, 0, 0, 0, 0, 0]]

def blkList5 : List (Fin 8 → ℤ) := [![-2, 0, 0, -2, 0, 0, 0, 0], ![-2, 0, 0, 2, 0, 0, 0, 0], ![0, -2, -2, 0, 0, 0, 0, 0], ![0, -2, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -2, 0, -2, 0], ![0, 0, 0, 0, -2, 0, 2, 0], ![0, 0, 0, 0, 0, -2, 0, -2], ![0, 0, 0, 0, 0, -2, 0, 2], ![0, 0, 0, 0, 0, 2, 0, -2], ![0, 0, 0, 0, 0, 2, 0, 2], ![0, 0, 0, 0, 2, 0, -2, 0], ![0, 0, 0, 0, 2, 0, 2, 0], ![0, 2, -2, 0, 0, 0, 0, 0], ![0, 2, 2, 0, 0, 0, 0, 0], ![2, 0, 0, -2, 0, 0, 0, 0], ![2, 0, 0, 2, 0, 0, 0, 0]]

def blkList6 : List (Fin 8 → ℤ) := [![-2, 0, 0, 0, 0, -2, 0, 0], ![-2, 0, 0, 0, 0, 2, 0, 0], ![0, -2, 0, 0, -2, 0, 0, 0], ![0, -2, 0, 0, 2, 0, 0, 0], ![0, 0, -2, -2, 0, 0, 0, 0], ![0, 0, -2, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -2, -2], ![0, 0, 0, 0, 0, 0, -2, 2], ![0, 0, 0, 0, 0, 0, 2, -2], ![0, 0, 0, 0, 0, 0, 2, 2], ![0, 0, 2, -2, 0, 0, 0, 0], ![0, 0, 2, 2, 0, 0, 0, 0], ![0, 2, 0, 0, -2, 0, 0, 0], ![0, 2, 0, 0, 2, 0, 0, 0], ![2, 0, 0, 0, 0, -2, 0, 0], ![2, 0, 0, 0, 0, 2, 0, 0]]

def blkList7 : List (Fin 8 → ℤ) := [![-1, -1, -1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, 1, 1, 1, 1], ![-1, -1, 1, 1, -1, -1, 1, 1], ![-1, -1, 1, 1, 1, 1, -1, -1], ![-1, 1, -1, 1, -1, 1, -1, 1], ![-1, 1, -1, 1, 1, -1, 1, -1], ![-1, 1, 1, -1, -1, 1, 1, -1], ![-1, 1, 1, -1, 1, -1, -1, 1], ![1, -1, -1, 1, -1, 1, 1, -1], ![1, -1, -1, 1, 1, -1, -1, 1], ![1, -1, 1, -1, -1, 1, -1, 1], ![1, -1, 1, -1, 1, -1, 1, -1], ![1, 1, -1, -1, -1, -1, 1, 1], ![1, 1, -1, -1, 1, 1, -1, -1], ![1, 1, 1, 1, -1, -1, -1, -1], ![1, 1, 1, 1, 1, 1, 1, 1]]

def blkList8 : List (Fin 8 → ℤ) := [![-1, -1, -1, -1, -1, -1, 1, 1], ![-1, -1, -1, -1, 1, 1, -1, -1], ![-1, -1, 1, 1, -1, -1, -1, -1], ![-1, -1, 1, 1, 1, 1, 1, 1], ![-1, 1, -1, 1, -1, 1, 1, -1], ![-1, 1, -1, 1, 1, -1, -1, 1], ![-1, 1, 1, -1, -1, 1, -1, 1], ![-1, 1, 1, -1, 1, -1, 1, -1], ![1, -1, -1, 1, -1, 1, -1, 1], ![1, -1, -1, 1, 1, -1, 1, -1], ![1, -1, 1, -1, -1, 1, 1, -1], ![1, -1, 1, -1, 1, -1, -1, 1], ![1, 1, -1, -1, -1, -1, -1, -1], ![1, 1, -1, -1, 1, 1, 1, 1], ![1, 1, 1, 1, -1, -1, 1, 1], ![1, 1, 1, 1, 1, 1, -1, -1]]

def blkList9 : List (Fin 8 → ℤ) := [![-1, -1, -1, -1, -1, 1, -1, 1], ![-1, -1, -1, -1, 1, -1, 1, -1], ![-1, -1, 1, 1, -1, 1, 1, -1], ![-1, -1, 1, 1, 1, -1, -1, 1], ![-1, 1, -1, 1, -1, -1, -1, -1], ![-1, 1, -1, 1, 1, 1, 1, 1], ![-1, 1, 1, -1, -1, -1, 1, 1], ![-1, 1, 1, -1, 1, 1, -1, -1], ![1, -1, -1, 1, -1, -1, 1, 1], ![1, -1, -1, 1, 1, 1, -1, -1], ![1, -1, 1, -1, -1, -1, -1, -1], ![1, -1, 1, -1, 1, 1, 1, 1], ![1, 1, -1, -1, -1, 1, 1, -1], ![1, 1, -1, -1, 1, -1, -1, 1], ![1, 1, 1, 1, -1, 1, -1, 1], ![1, 1, 1, 1, 1, -1, 1, -1]]

def blkList10 : List (Fin 8 → ℤ) := [![-1, -1, -1, -1, -1, 1, 1, -1], ![-1, -1, -1, -1, 1, -1, -1, 1], ![-1, -1, 1, 1, -1, 1, -1, 1], ![-1, -1, 1, 1, 1, -1, 1, -1], ![-1, 1, -1, 1, -1, -1, 1, 1], ![-1, 1, -1, 1, 1, 1, -1, -1], ![-1, 1, 1, -1, -1, -1, -1, -1], ![-1, 1, 1, -1, 1, 1, 1, 1], ![1, -1, -1, 1, -1, -1, -1, -1], ![1, -1, -1, 1, 1, 1, 1, 1], ![1, -1, 1, -1, -1, -1, 1, 1], ![1, -1, 1, -1, 1, 1, -1, -1], ![1, 1, -1, -1, -1, 1, -1, 1], ![1, 1, -1, -1, 1, -1, 1, -1], ![1, 1, 1, 1, -1, 1, 1, -1], ![1, 1, 1, 1, 1, -1, -1, 1]]

def blkList11 : List (Fin 8 → ℤ) := [![-1, -1, -1, 1, -1, -1, -1, 1], ![-1, -1, -1, 1, 1, 1, 1, -1], ![-1, -1, 1, -1, -1, -1, 1, -1], ![-1, -1, 1, -1, 1, 1, -1, 1], ![-1, 1, -1, -1, -1, 1, -1, -1], ![-1, 1, -1, -1, 1, -1, 1, 1], ![-1, 1, 1, 1, -1, 1, 1, 1], ![-1, 1, 1, 1, 1, -1, -1, -1], ![1, -1, -1, -1, -1, 1, 1, 1], ![1, -1, -1, -1, 1, -1, -1, -1], ![1, -1, 1, 1, -1, 1, -1, -1], ![1, -1, 1, 1, 1, -1, 1, 1], ![1, 1, -1, 1, -1, -1, 1, -1], ![1, 1, -1, 1, 1, 1, -1, 1], ![1, 1, 1, -1, -1, -1, -1, 1], ![1, 1, 1, -1, 1, 1, 1, -1]]

def blkList12 : List (Fin 8 → ℤ) := [![-1, -1, -1, 1, -1, -1, 1, -1], ![-1, -1, -1, 1, 1, 1, -1, 1], ![-1, -1, 1, -1, -1, -1, -1, 1], ![-1, -1, 1, -1, 1, 1, 1, -1], ![-1, 1, -1, -1, -1, 1, 1, 1], ![-1, 1, -1, -1, 1, -1, -1, -1], ![-1, 1, 1, 1, -1, 1, -1, -1], ![-1, 1, 1, 1, 1, -1, 1, 1], ![1, -1, -1, -1, -1, 1, -1, -1], ![1, -1, -1, -1, 1, -1, 1, 1], ![1, -1, 1, 1, -1, 1, 1, 1], ![1, -1, 1, 1, 1, -1, -1, -1], ![1, 1, -1, 1, -1, -1, -1, 1], ![1, 1, -1, 1, 1, 1, 1, -1], ![1, 1, 1, -1, -1, -1, 1, -1], ![1, 1, 1, -1, 1, 1, -1, 1]]

def blkList13 : List (Fin 8 → ℤ) := [![-1, -1, -1, 1, -1, 1, -1, -1], ![-1, -1, -1, 1, 1, -1, 1, 1], ![-1, -1, 1, -1, -1, 1, 1, 1], ![-1, -1, 1, -1, 1, -1, -1, -1], ![-1, 1, -1, -1, -1, -1, -1, 1], ![-1, 1, -1, -1, 1, 1, 1, -1], ![-1, 1, 1, 1, -1, -1, 1, -1], ![-1, 1, 1, 1, 1, 1, -1, 1], ![1, -1, -1, -1, -1, -1, 1, -1], ![1, -1, -1, -1, 1, 1, -1, 1], ![1, -1, 1, 1, -1, -1, -1, 1], ![1, -1, 1, 1, 1, 1, 1, -1], ![1, 1, -1, 1, -1, 1, 1, 1], ![1, 1, -1, 1, 1, -1, -1, -1], ![1, 1, 1, -1, -1, 1, -1, -1], ![1, 1, 1, -1, 1, -1, 1, 1]]

def blkList14 : List (Fin 8 → ℤ) := [![-1, -1, -1, 1, -1, 1, 1, 1], ![-1, -1, -1, 1, 1, -1, -1, -1], ![-1, -1, 1, -1, -1, 1, -1, -1], ![-1, -1, 1, -1, 1, -1, 1, 1], ![-1, 1, -1, -1, -1, -1, 1, -1], ![-1, 1, -1, -1, 1, 1, -1, 1], ![-1, 1, 1, 1, -1, -1, -1, 1], ![-1, 1, 1, 1, 1, 1, 1, -1], ![1, -1, -1, -1, -1, -1, -1, 1], ![1, -1, -1, -1, 1, 1, 1, -1], ![1, -1, 1, 1, -1, -1, 1, -1], ![1, -1, 1, 1, 1, 1, -1, 1], ![1, 1, -1, 1, -1, 1, -1, -1], ![1, 1, -1, 1, 1, -1, 1, 1], ![1, 1, 1, -1, -1, 1, 1, 1], ![1, 1, 1, -1, 1, -1, -1, -1]]

def blkList : Fin 15 → List (Fin 8 → ℤ) := ![blkList0, blkList1, blkList2, blkList3, blkList4, blkList5, blkList6, blkList7, blkList8, blkList9, blkList10, blkList11, blkList12, blkList13, blkList14]

/-- The block `k`: the roots of frame `k`. -/
def blk (k : Fin 15) : Finset (Fin 8 → ℤ) := (blkList k).toFinset

/-- What is checked on each literal block: 16 distinct vectors, each an E₈ root of frame `k` with its negative in the
block, and the block's second moment `16 I`. -/
def BlockSpec (k : Fin 15) : Prop :=
  (blkList k).Nodup ∧ (blkList k).length = 16 ∧
    (∀ x ∈ blkList k, InE8 x ∧ ∑ i, x i ^ 2 = 8 ∧ blockOf x = k ∧ -x ∈ blkList k) ∧
    ∀ i j : Fin 8, ∑ γ ∈ blk k, γ i * γ j = if i = j then 16 else 0

instance (k : Fin 15) : Decidable (BlockSpec k) := by unfold BlockSpec; infer_instance

theorem blockSpec_0 : BlockSpec 0 := by decide +kernel

theorem blockSpec_1 : BlockSpec 1 := by decide +kernel

theorem blockSpec_2 : BlockSpec 2 := by decide +kernel

theorem blockSpec_3 : BlockSpec 3 := by decide +kernel

theorem blockSpec_4 : BlockSpec 4 := by decide +kernel

theorem blockSpec_5 : BlockSpec 5 := by decide +kernel

theorem blockSpec_6 : BlockSpec 6 := by decide +kernel

theorem blockSpec_7 : BlockSpec 7 := by decide +kernel

theorem blockSpec_8 : BlockSpec 8 := by decide +kernel

theorem blockSpec_9 : BlockSpec 9 := by decide +kernel

theorem blockSpec_10 : BlockSpec 10 := by decide +kernel

theorem blockSpec_11 : BlockSpec 11 := by decide +kernel

theorem blockSpec_12 : BlockSpec 12 := by decide +kernel

theorem blockSpec_13 : BlockSpec 13 := by decide +kernel

theorem blockSpec_14 : BlockSpec 14 := by decide +kernel

theorem blockSpec (k : Fin 15) : BlockSpec k := by
  fin_cases k
  exacts [blockSpec_0, blockSpec_1, blockSpec_2, blockSpec_3, blockSpec_4, blockSpec_5, blockSpec_6, blockSpec_7,
    blockSpec_8, blockSpec_9, blockSpec_10, blockSpec_11, blockSpec_12, blockSpec_13, blockSpec_14]

theorem blk_sub (k : Fin 15) : blk k ⊆ e8RootsDbl := fun x hx => by
  obtain ⟨h1, h2, -, -⟩ := (blockSpec k).2.2.1 x (List.mem_toFinset.mp hx)
  exact mem_R.mpr ⟨h1, h2⟩

theorem blk_of {k : Fin 15} {x : Fin 8 → ℤ} (hx : x ∈ blk k) : blockOf x = k :=
  ((blockSpec k).2.2.1 x (List.mem_toFinset.mp hx)).2.2.1

theorem blk_neg (k : Fin 15) : ∀ γ ∈ blk k, -γ ∈ blk k := fun γ hγ =>
  List.mem_toFinset.mpr ((blockSpec k).2.2.1 γ (List.mem_toFinset.mp hγ)).2.2.2

/-- **Fifteen blocks of sixteen.** -/
theorem blk_card (k : Fin 15) : (blk k).card = 16 := by
  rw [blk, List.toFinset_card_of_nodup (blockSpec k).1, (blockSpec k).2.1]

/-- **The partition**: the fifteen frames are disjoint and cover the 240 roots. -/
theorem partition : (Finset.univ : Finset (Fin 15)).biUnion blk = e8RootsDbl ∧
    ∀ k l : Fin 15, k ≠ l → Disjoint (blk k) (blk l) := by
  have hdisj : ∀ k l : Fin 15, k ≠ l → Disjoint (blk k) (blk l) := fun k l hkl =>
    Finset.disjoint_left.mpr fun x hk hl => hkl ((blk_of hk).symm.trans (blk_of hl))
  refine ⟨Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr fun k _ => blk_sub k) ?_, hdisj⟩
  rw [Finset.card_biUnion (fun k _ l _ h => hdisj k l h), e8RootsDbl_card]
  simp [blk_card]

theorem mem_blk_iff {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) (k : Fin 15) : x ∈ blk k ↔ blockOf x = k := by
  refine ⟨blk_of, fun h => ?_⟩
  rw [← partition.1] at hx
  obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp hx
  rwa [← h, blk_of hl]

theorem blk_eq_filter (k : Fin 15) : blk k = e8RootsDbl.filter fun x => blockOf x = k := by
  ext x
  constructor
  · intro h; exact Finset.mem_filter.mpr ⟨blk_sub k h, blk_of h⟩
  · intro h; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h; exact (mem_blk_iff h1 k).mpr h2

/-- **Each block is an orthogonal frame**: `Σ_{γ ∈ block} γγᵀ = 16 I` (doubled), i.e. its 8 lines are orthogonal. -/
theorem block_moment (k : Fin 15) : ∀ i j : Fin 8, ∑ γ ∈ blk k, γ i * γ j = if i = j then 16 else 0 :=
  (blockSpec k).2.2.2

/-- **No edge inside a block**: every block is an independent set of the root graph. -/
theorem block_independent (k : Fin 15) {α : Fin 8 → ℤ} (hα : α ∈ blk k) : cnt (blk k) α 4 = 0 := by
  have hR := blk_sub k hα
  have h := split_sq (blk_sub k) (blk_neg k) (block_moment k) hR
  rw [if_pos hα, if_pos (blk_neg k α hα)] at h
  omega

/-- **Four neighbours in every other block.** -/
theorem other_block_neighbours {k l : Fin 15} (hkl : k ≠ l) {α : Fin 8 → ℤ} (hα : α ∈ blk k) :
    cnt (blk l) α 4 = 4 := by
  have hR := blk_sub k hα
  have h := split_sq (blk_sub l) (blk_neg l) (block_moment l) hR
  have n1 : α ∉ blk l := fun h' => hkl ((blk_of hα).symm.trans (blk_of h'))
  have n2 : -α ∉ blk l := fun h' => n1 (by simpa using blk_neg l _ h')
  rw [if_neg n1, if_neg n2] at h
  omega

/-- Each block's roots sum to zero. -/
theorem blk_sum_zero (k : Fin 15) (j : Fin 8) : ∑ γ ∈ blk k, γ j = 0 := by
  have h := sum_neg_invariant (blk_neg k) (fun γ => γ j)
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at h
  linarith

/-- The block indicator `Z` (`240 × 15`) and the averaging map `C = Zᵀ/16`. -/
def Z : Matrix Root (Fin 15) ℚ := fun β k => if blockOf β.1 = k then 1 else 0

def Cavg : Matrix (Fin 15) Root ℚ := (1 / 16 : ℚ) • Zᵀ

theorem sum_Z {k : Fin 15} (f : (Fin 8 → ℤ) → ℚ) :
    ∑ β : Root, Z β k * f β.1 = ∑ β ∈ blk k, f β := by
  simp only [Z, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_coe_sort e8RootsDbl (fun β => if blockOf β = k then f β else 0), ← Finset.sum_filter,
    blk_eq_filter]

/-- **`CX = 0`**: averaging over a block kills the root field. -/
theorem block_average_kills_field : Cavg * X = 0 := by
  ext k i
  simp only [Cavg, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, X,
    Matrix.zero_apply, smul_eq_mul]
  simp only [mul_assoc]
  rw [← Finset.mul_sum, sum_Z (fun β => ((β i : ℤ) : ℚ) / 2), ← Finset.sum_div, ← Int.cast_sum, blk_sum_zero]
  simp

theorem AZ_apply (β : Root) (l : Fin 15) : (A * Z) β l = (cnt (blk l) β.1 4 : ℚ) := by
  simp only [Matrix.mul_apply, A, Z, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_coe_sort e8RootsDbl (fun γ => if dd β.1 γ = 4 then (if blockOf γ = l then (1 : ℚ) else 0) else 0),
    cnt, blk_eq_filter, Finset.filter_filter, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun γ _ => by split_ifs <;> simp_all

/-- **`Q = CAZ = 4(J − I)`**: the block quotient is the complete graph, not `B₂(167)`. -/
theorem block_quotient : Cavg * A * Z = Matrix.of (fun k l : Fin 15 => if k = l then (0 : ℚ) else 4) := by
  ext k l
  rw [Matrix.mul_assoc]
  simp only [Cavg, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Matrix.of_apply]
  simp_rw [← Matrix.mul_apply, AZ_apply]
  simp only [mul_assoc]
  rw [← Finset.mul_sum, sum_Z (fun x => (cnt (blk l) x 4 : ℚ))]
  rw [Finset.sum_congr rfl (fun x hx => show (cnt (blk l) x 4 : ℚ) = if k = l then 0 else 4 by
    split_ifs with hkl
    · subst hkl; rw [block_independent k hx]; simp
    · rw [other_block_neighbours hkl hx]; norm_num), Finset.sum_const, blk_card]
  split_ifs <;> norm_num

/-! ## 8 + 8 in the two shells, for any trace-4 fold -/

/-- **Every frame splits 8 + 8**: if a symmetric real `P` of trace 4 gives each root `γ` (doubled) one of the two values
`γᵀPγ = 4(1 + s)` or `4(1 − s)`, `s ≠ 0` (the fold projector's two shells `1 ± 1/√5`), then each block has exactly 8 roots
in the first shell. Only `Σ_{γ∈block} γγᵀ = 16 I` is used: `Σ γᵀPγ = 16 tr P = 64 = 16·4 + 4s(n₊ − n₋)`. -/
theorem frame_shell_split (P : Matrix (Fin 8) (Fin 8) ℝ) (hP : P.trace = 4) (s : ℝ) (hs : s ≠ 0)
    (hval : ∀ γ ∈ e8RootsDbl, (∑ i, ∑ j, P i j * γ i * γ j : ℝ) = 4 * (1 + s) ∨
      (∑ i, ∑ j, P i j * γ i * γ j : ℝ) = 4 * (1 - s)) (k : Fin 15) :
    ((blk k).filter fun γ => (∑ i, ∑ j, P i j * γ i * γ j : ℝ) = 4 * (1 + s)).card = 8 := by
  set q : (Fin 8 → ℤ) → ℝ := fun γ => ∑ i, ∑ j, P i j * γ i * γ j
  have hsum : ∑ γ ∈ blk k, q γ = 64 := by
    have hm := block_moment k
    calc ∑ γ ∈ blk k, q γ = ∑ i, ∑ j, P i j * ((∑ γ ∈ blk k, γ i * γ j : ℤ) : ℝ) := by
          simp only [q]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ i, P i i * 16 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [hm]; simp
      _ = 64 := by
          rw [← Finset.sum_mul]; simp only [Matrix.trace, Matrix.diag] at hP; rw [hP]; norm_num
  set F := (blk k).filter fun γ => q γ = 4 * (1 + s)
  have hsplit : ∑ γ ∈ blk k, q γ = (F.card : ℝ) * (4 * (1 + s)) + ((blk k).card - F.card : ℝ) * (4 * (1 - s)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (blk k) (fun γ => q γ = 4 * (1 + s))]
    have h1 : ∑ γ ∈ F, q γ = F.card * (4 * (1 + s)) := by
      rw [Finset.sum_congr rfl fun γ hγ => (Finset.mem_filter.mp hγ).2, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ γ ∈ (blk k).filter (fun γ => ¬ q γ = 4 * (1 + s)), q γ =
        ((blk k).filter (fun γ => ¬ q γ = 4 * (1 + s))).card * (4 * (1 - s)) := by
      rw [Finset.sum_congr rfl fun γ hγ => ?_, Finset.sum_const, nsmul_eq_mul]
      obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hγ
      exact (hval γ (blk_sub k hb)).resolve_left hn
    have hc := Finset.card_filter_add_card_filter_not (s := blk k) (fun γ => q γ = 4 * (1 + s))
    rw [h1, h2]
    have : (((blk k).filter (fun γ => ¬ q γ = 4 * (1 + s))).card : ℝ) = (blk k).card - F.card := by
      rw [← hc]; push_cast; ring
    rw [this]
  rw [hsum, blk_card] at hsplit
  have : (F.card : ℝ) = 8 := by
    have : 8 * s * ((F.card : ℝ) - 8) = 0 := by push_cast at hsplit; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linarith : s = 0) hs
    · linarith
  exact_mod_cast this

end RH.ThesisCh4.RootGraph

#print axioms RH.ThesisCh4.RootGraph.dot_values
#print axioms RH.ThesisCh4.RootGraph.neighbours_card
#print axioms RH.ThesisCh4.RootGraph.neighbours_sum
#print axioms RH.ThesisCh4.RootGraph.root_field
#print axioms RH.ThesisCh4.RootGraph.partition
#print axioms RH.ThesisCh4.RootGraph.blk_card
#print axioms RH.ThesisCh4.RootGraph.block_moment
#print axioms RH.ThesisCh4.RootGraph.block_independent
#print axioms RH.ThesisCh4.RootGraph.other_block_neighbours
#print axioms RH.ThesisCh4.RootGraph.block_average_kills_field
#print axioms RH.ThesisCh4.RootGraph.block_quotient
#print axioms RH.ThesisCh4.RootGraph.frame_shell_split
