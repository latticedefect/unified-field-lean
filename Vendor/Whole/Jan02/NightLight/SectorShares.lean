import Vendor.Whole.Jan02.NightLight.HorizonLatitudes
import Vendor.Whole.Dec31.ThesisCh8.E8Moments

/-!
# How much of a root the colourless roots see: the share outside colour, squared

Tom's §8.1 and §8.3: each root of `E₈` has the fourth moment `144 = 32 + 112` against all 240; the roots split as `240 = 72 + 6 + 162` under colour.

**What the tree had**, used by name. The three sets (`RH.ThesisCh8.neutral`, `colourA2`, `matter`), and the fourth moment of all the roots in every direction, `36 |x|⁴` (`RH.ThesisCh8.Sept.design_moments`). `RH.ThesisCh8.confinement_split` has the 112 by angle.
The header of `Dec30/ThesisCh8/Roots.lean` lists counts as "Not in Lean here"; that is stale. The counts of the sets and sectors were closed since by `RH.ThesisCh8.Sept.colour_split` and `three_references`, the axis swap by `not_a_duality`, the neutral roots' `72 + 72` by `neutral_to_coloured` (`Dec31/ThesisCh8/Counts.lean`, `Tables.lean`); the rest is here.

For a vector `x` of eight numbers let `c` be its part in the plane of colour (the first three coordinates less their mean) and `p` the rest, so `|x|² = |p|² + |c|²` (`colourSq`, `restSq`).
* **`neutral_share`**: over the 72 colourless roots `∑ (x·y)⁴ = 18 |p|⁴`, for every `x`. **`colour_share`**: over the six colour roots it is `9 |c|⁴`. **`matter_share`**: over the other 162 it is `36 |x|⁴ − 18 |p|⁴ − 9 |c|⁴`.
* **`matter_root`**: each of the 162 has `|p|² = 4/3`, `|c|² = 2/3`, so it sees `32` in the colourless roots, `4` in the colour roots and `108` in matter. So the chapter's `32 + 112` is also a split by sector, and of the 112 the colour roots give 4.
* **`weights`**: 27 of the 162 have each of the six weights of `3 ⊕ 3̄`. **`triality`**: `(x₀ + x₁ + x₂) mod 3` is `0` on 78 roots, `1` on 81 and `2` on 81.

**What it teaches.** What the colourless roots see of a vector is not its direction but one number, how much of it lies outside colour. So a quark's 32 is `18 (4/3)²`: two thirds of its square length is outside colour.

**Triviality check.** The colourless roots are `E₆`'s and the colour roots `A₂`'s; that such a system has a fourth moment that is round in its own space is classical. Here it is 72 and 6 explicit terms and algebra. The counts are sums over the 35 parts in space.

**What it is not.** That a quark is confined is not in it. The moment is a count of angles.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.SectorShares

open Finset Matrix RH.GluedGenus RH.ThesisCh8 RH.NightLight.HorizonLatitudes

/-- The square length of the part in the plane of colour. -/
def colourSq (x : Fin 8 → ℚ) : ℚ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - (x 0 + x 1 + x 2) ^ 2 / 3

/-- The square length of the rest. -/
def restSq (x : Fin 8 → ℚ) : ℚ := ∑ i, x i ^ 2 - colourSq x

/-- The product of `x` with a root, which is half its doubled coordinates. -/
def pair (x : Fin 8 → ℚ) (y : Fin 8 → ℤ) : ℚ := ∑ i, x i * ((y i : ℚ) / 2)

/-! ## The colourless roots -/

attribute [local irreducible] RH.GluedGenus.e8RootsDbl

/-- The 40 roots with no part in space, by their other five coordinates. -/
def dark : List (Fin 5 → ℤ) := [
  ![-2, -2, 0, 0, 0], ![-2, 0, -2, 0, 0], ![-2, 0, 0, -2, 0], ![-2, 0, 0, 0, -2], ![-2, 0, 0, 0, 2], ![-2, 0, 0, 2, 0], ![-2, 0, 2, 0, 0], ![-2, 2, 0, 0, 0],
  ![0, -2, -2, 0, 0], ![0, -2, 0, -2, 0], ![0, -2, 0, 0, -2], ![0, -2, 0, 0, 2], ![0, -2, 0, 2, 0], ![0, -2, 2, 0, 0], ![0, 0, -2, -2, 0], ![0, 0, -2, 0, -2],
  ![0, 0, -2, 0, 2], ![0, 0, -2, 2, 0], ![0, 0, 0, -2, -2], ![0, 0, 0, -2, 2], ![0, 0, 0, 2, -2], ![0, 0, 0, 2, 2], ![0, 0, 2, -2, 0], ![0, 0, 2, 0, -2],
  ![0, 0, 2, 0, 2], ![0, 0, 2, 2, 0], ![0, 2, -2, 0, 0], ![0, 2, 0, -2, 0], ![0, 2, 0, 0, -2], ![0, 2, 0, 0, 2], ![0, 2, 0, 2, 0], ![0, 2, 2, 0, 0],
  ![2, -2, 0, 0, 0], ![2, 0, -2, 0, 0], ![2, 0, 0, -2, 0], ![2, 0, 0, 0, -2], ![2, 0, 0, 0, 2], ![2, 0, 0, 2, 0], ![2, 0, 2, 0, 0], ![2, 2, 0, 0, 0]]

/-- The 16 over `(1, 1, 1)`. -/
def spinA : List (Fin 5 → ℤ) := [
  ![-1, -1, -1, -1, 1], ![-1, -1, -1, 1, -1], ![-1, -1, 1, -1, -1], ![-1, -1, 1, 1, 1], ![-1, 1, -1, -1, -1], ![-1, 1, -1, 1, 1], ![-1, 1, 1, -1, 1], ![-1, 1, 1, 1, -1],
  ![1, -1, -1, -1, -1], ![1, -1, -1, 1, 1], ![1, -1, 1, -1, 1], ![1, -1, 1, 1, -1], ![1, 1, -1, -1, 1], ![1, 1, -1, 1, -1], ![1, 1, 1, -1, -1], ![1, 1, 1, 1, 1]]

/-- The 16 over `(−1, −1, −1)`. -/
def spinB : List (Fin 5 → ℤ) := [
  ![-1, -1, -1, -1, -1], ![-1, -1, -1, 1, 1], ![-1, -1, 1, -1, 1], ![-1, -1, 1, 1, -1], ![-1, 1, -1, -1, 1], ![-1, 1, -1, 1, -1], ![-1, 1, 1, -1, -1], ![-1, 1, 1, 1, 1],
  ![1, -1, -1, -1, 1], ![1, -1, -1, 1, -1], ![1, -1, 1, -1, -1], ![1, -1, 1, 1, 1], ![1, 1, -1, -1, -1], ![1, 1, -1, 1, 1], ![1, 1, 1, -1, 1], ![1, 1, 1, 1, -1]]

theorem list_eq {S : Finset ℤ} {Q : (Fin 5 → ℤ) → Prop} [DecidablePred Q] {L : List (Fin 5 → ℤ)} (hn : L.Nodup) (hL : ∀ y ∈ L, (∀ i, y i ∈ S) ∧ Q y)
    (hc : #((five S).filter Q) = L.length) : (five S).filter Q = L.toFinset := by
  symm
  refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [hc, List.toFinset_card_of_nodup hn])
  have h := hL y (List.mem_toFinset.1 hy)
  exact mem_filter.2 ⟨Fintype.mem_piFinset.2 h.1, h.2⟩

theorem dark_nodup : dark.Nodup := by decide +kernel
theorem spinA_nodup : spinA.Nodup := by decide +kernel
theorem spinB_nodup : spinB.Nodup := by decide +kernel

theorem dark_eq : (five {-2, 0, 2}).filter (fun y => ∑ i, y i ^ 2 = 8) = dark.toFinset :=
  list_eq dark_nodup (by decide +kernel) five_even.1

theorem spinA_eq : (five {-1, 1}).filter (fun y => (∑ i, y i) % 4 = 1) = spinA.toFinset :=
  list_eq spinA_nodup (by decide +kernel) five_odd.1

theorem spinB_eq : (five {-1, 1}).filter (fun y => (∑ i, y i) % 4 = 3) = spinB.toFinset :=
  list_eq spinB_nodup (by decide +kernel) five_odd.2

theorem fibre_sum {t : ℤ × ℤ × ℤ} {P : Finset (Fin 5 → ℤ)} (h : ∀ y, glue t y ∈ e8RootsDbl ↔ y ∈ P) (G : (Fin 8 → ℤ) → ℚ) :
    ∑ x ∈ e8RootsDbl with space x = t, G x = ∑ y ∈ P, G (glue t y) := by
  refine sum_nbij' rest (glue t) (fun x hx => ?_) (fun y hy => ?_) (fun x hx => ?_) (fun y _ => rest_glue t y) (fun x hx => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact (h _).1 (by rwa [glue_rest h2])
  · exact mem_filter.2 ⟨(h y).2 hy, space_glue t y⟩
  · exact glue_rest (mem_filter.1 hx).2
  · rw [glue_rest (mem_filter.1 hx).2]

/-- The square length of a root, in its part in space and the rest. -/
theorem root_len {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) : len (space x) + (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2) = 8 := by
  have h : ∑ i, x i ^ 2 = 8 := by
    simp only [e8RootsDbl, mem_union, mem_filter] at hx
    rcases hx with h | h <;> exact h.2.2
  rw [Fin.sum_univ_eight] at h
  simp only [len, space]; linarith

/-- A sum over the colourless roots. -/
theorem neutral_sum (G : (Fin 8 → ℤ) → ℚ) : ∑ x ∈ neutral, G x =
    (dark.map fun y => G (glue (0, 0, 0) y)).sum + ((spinA.map fun y => G (glue (1, 1, 1) y)).sum + (spinB.map fun y => G (glue (-1, -1, -1) y)).sum) := by
  have hm : ∀ x ∈ neutral, space x ∈ ({(0, 0, 0), (1, 1, 1), (-1, -1, -1)} : Finset (ℤ × ℤ × ℤ)) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
    have h4 := space_mem h1
    have h5 := root_len h1
    have h6 : len (space x) ≤ 8 := by nlinarith [sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5), sq_nonneg (x 6), sq_nonneg (x 7)]
    have h7 : (space x).1 = (space x).2.1 ∧ (space x).2.1 = (space x).2.2 := ⟨h2, h3⟩
    generalize space x = t at h4 h6 h7
    revert t; decide
  have hf : ∀ t : ℤ × ℤ × ℤ, t.1 = t.2.1 → t.2.1 = t.2.2 → neutral.filter (fun x => space x = t) = e8RootsDbl.filter fun x => space x = t := by
    intro t h1 h2
    rw [neutral, filter_filter]
    refine filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    subst h; exact ⟨h1, h2⟩
  rw [← sum_fiberwise_of_maps_to hm, sum_insert (by decide), sum_insert (by decide), sum_singleton, hf _ rfl rfl, hf _ rfl rfl, hf _ rfl rfl,
    fibre_sum (even_mem (t := (0, 0, 0)) (by decide) (by decide) (by decide)), fibre_sum (odd_mem (t := (1, 1, 1)) (by decide) (by decide) (by decide)),
    fibre_sum (odd_mem (t := (-1, -1, -1)) (by decide) (by decide) (by decide)),
    show (8 : ℤ) - len (0, 0, 0) = 8 by decide, show (-along (1, 1, 1)) % 4 = 1 by decide, show (-along (-1, -1, -1)) % 4 = 3 by decide,
    dark_eq, spinA_eq, spinB_eq, List.sum_toFinset _ dark_nodup, List.sum_toFinset _ spinA_nodup, List.sum_toFinset _ spinB_nodup]

theorem pair_glue (x : Fin 8 → ℚ) (a b c d e f g h : ℤ) : pair x (glue (a, b, c) ![d, e, f, g, h]) =
    (x 0 * a + x 1 * b + x 2 * c + x 3 * d + x 4 * e + x 5 * f + x 6 * g + x 7 * h) / 2 := by
  simp only [pair, Fin.sum_univ_eight, glue]
  simp
  ring

theorem dark_sum (x : Fin 8 → ℚ) : (dark.map fun y => pair x (glue (0, 0, 0) y) ^ 4).sum =
    12 * (x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2) ^ 2 + 4 * (x 3 ^ 4 + x 4 ^ 4 + x 5 ^ 4 + x 6 ^ 4 + x 7 ^ 4) := by
  simp only [dark, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair_glue]
  generalize x 0 = s0; generalize x 1 = s1; generalize x 2 = s2
  generalize x 3 = a; generalize x 4 = b; generalize x 5 = c; generalize x 6 = d; generalize x 7 = e
  push_cast
  ring

/-- Half the sum over the two spinors: the two give the same. -/
def spinors (s a b c d e : ℚ) : ℚ :=
  (3 * (s ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) ^ 2 - 2 * (s ^ 4 + a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + e ^ 4))

theorem spinA_sum (x : Fin 8 → ℚ) : (spinA.map fun y => pair x (glue (1, 1, 1) y) ^ 4).sum = spinors (x 0 + x 1 + x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by
  have e : ∀ d1 d2 d3 d4 d5 : ℤ, pair x (glue (1, 1, 1) ![d1, d2, d3, d4, d5]) = ((x 0 + x 1 + x 2) + x 3 * d1 + x 4 * d2 + x 5 * d3 + x 6 * d4 + x 7 * d5) / 2 :=
    fun _ _ _ _ _ => by rw [pair_glue]; push_cast; ring
  simp only [spinA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e]
  generalize x 0 + x 1 + x 2 = s
  generalize x 3 = a; generalize x 4 = b; generalize x 5 = c; generalize x 6 = d; generalize x 7 = e
  push_cast
  unfold spinors
  ring

theorem spinB_sum (x : Fin 8 → ℚ) : (spinB.map fun y => pair x (glue (-1, -1, -1) y) ^ 4).sum = spinors (x 0 + x 1 + x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by
  have e : ∀ d1 d2 d3 d4 d5 : ℤ, pair x (glue (-1, -1, -1) ![d1, d2, d3, d4, d5]) = (-(x 0 + x 1 + x 2) + x 3 * d1 + x 4 * d2 + x 5 * d3 + x 6 * d4 + x 7 * d5) / 2 :=
    fun _ _ _ _ _ => by rw [pair_glue]; push_cast; ring
  simp only [spinB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e]
  generalize x 0 + x 1 + x 2 = s
  generalize x 3 = a; generalize x 4 = b; generalize x 5 = c; generalize x 6 = d; generalize x 7 = e
  push_cast
  unfold spinors
  ring

/-- **What the colourless roots see of a vector is the square of its square length outside colour.** -/
theorem neutral_share (x : Fin 8 → ℚ) : ∑ y ∈ neutral, pair x y ^ 4 = 18 * restSq x ^ 2 := by
  rw [neutral_sum, dark_sum, spinA_sum, spinB_sum, restSq, colourSq, Fin.sum_univ_eight]
  unfold spinors
  ring

/-! ## The colour roots and matter -/

/-- The six colour roots. -/
def six : List (ℤ × ℤ × ℤ) := [(2, -2, 0), (-2, 2, 0), (2, 0, -2), (-2, 0, 2), (0, 2, -2), (0, -2, 2)]

theorem colour_eq : colourA2 = (six.map fun t => glue t ![0, 0, 0, 0, 0]).toFinset := by
  ext x
  rw [colourA2, mem_filter, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨h, h3, h4, h5, h6, h7, hs⟩
    have h1 := space_mem h
    have h2 := root_len h
    rw [h3, h4, h5, h6, h7] at h2
    have h8 : space x ∈ six := by
      have h9 : along (space x) = 0 := hs
      have h10 : len (space x) = 8 := by linarith
      generalize space x = t at h1 h9 h10
      revert t; decide
    refine ⟨space x, h8, ?_⟩
    have e : rest x = ![0, 0, 0, 0, 0] := by
      funext i; fin_cases i
      exacts [h3, h4, h5, h6, h7]
    rw [← e]; exact glue_rest rfl
  · rintro ⟨t, ht, rfl⟩
    have h1 : t ∈ evens ∧ len t = 8 ∧ t.1 + t.2.1 + t.2.2 = 0 := by revert t; decide
    have h2 := h1.1
    simp only [evens, mem_product] at h2
    refine ⟨(even_mem h2.1 h2.2.1 h2.2.2 _).2 ?_, rfl, rfl, rfl, rfl, rfl, h1.2.2⟩
    rw [h1.2.1]; decide

/-- **The colour roots see the square of the square length inside colour.** -/
theorem colour_share (x : Fin 8 → ℚ) : ∑ y ∈ colourA2, pair x y ^ 4 = 9 * colourSq x ^ 2 := by
  rw [colour_eq, List.sum_toFinset _ (by decide +kernel)]
  simp only [six, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair_glue, colourSq]
  push_cast; ring

theorem disjoint_nc : Disjoint neutral colourA2 := by
  rw [disjoint_left]
  intro x h1 h2
  obtain ⟨h, a, b⟩ := mem_filter.1 h1
  obtain ⟨-, h3, h4, h5, h6, h7, hs⟩ := mem_filter.1 h2
  have h8 := root_len h
  have h0 : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by omega
  rw [h3, h4, h5, h6, h7, show space x = (0, 0, 0) by simp [space, h0]] at h8
  exact absurd h8 (by decide)

/-- The roots are the colourless ones, the colour roots and matter. -/
theorem three_sums (G : (Fin 8 → ℤ) → ℚ) : ∑ y ∈ e8RootsDbl, G y = ∑ y ∈ neutral, G y + ∑ y ∈ colourA2, G y + ∑ y ∈ matter, G y := by
  have e : matter = e8RootsDbl \ (neutral ∪ colourA2) := by
    ext x
    simp only [matter, neutral, colourA2, mem_filter, mem_sdiff, mem_union]
    tauto
  have hs : neutral ∪ colourA2 ⊆ e8RootsDbl := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [e, ← sum_union disjoint_nc, add_comm, sum_sdiff hs]

theorem all_share (x : Fin 8 → ℚ) : ∑ y ∈ e8RootsDbl, pair x y ^ 4 = 36 * (∑ i, x i ^ 2) ^ 2 := by
  have h := (RH.ThesisCh8.Sept.design_moments x).2.1
  rw [e8Roots, sum_image fun a _ b _ h => halve_injective_vendored h] at h
  have e : x ⬝ᵥ x = ∑ i, x i ^ 2 := sum_congr rfl fun i _ => (sq _).symm
  rw [e] at h
  rw [← h]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- **What matter sees.** -/
theorem matter_share (x : Fin 8 → ℚ) : ∑ y ∈ matter, pair x y ^ 4 = 36 * (∑ i, x i ^ 2) ^ 2 - 18 * restSq x ^ 2 - 9 * colourSq x ^ 2 := by
  have h := three_sums fun y => pair x y ^ 4
  rw [all_share, neutral_share, colour_share] at h
  linarith

/-- Which parts in space belong to matter. -/
def coloured (t : ℤ × ℤ × ℤ) : Prop := ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2) ∧ ¬ (len t = 8 ∧ along t = 0)

instance : DecidablePred coloured := fun t => by unfold coloured; infer_instance

theorem matter_space {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) : x ∈ matter ↔ coloured (space x) := by
  have h := root_len hx
  rw [matter, mem_filter, coloured]
  refine ⟨fun h1 => ⟨h1.2.1, fun h2 => h1.2.2 ?_⟩, fun h1 => ⟨hx, h1.1, fun h2 => h1.2 ?_⟩⟩
  · rw [h2.1] at h
    have a := sq_nonneg (x 3); have b := sq_nonneg (x 4); have c := sq_nonneg (x 5); have d := sq_nonneg (x 6); have e := sq_nonneg (x 7)
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by omega), pow_eq_zero_iff two_ne_zero |>.1 (by omega), pow_eq_zero_iff two_ne_zero |>.1 (by omega),
      pow_eq_zero_iff two_ne_zero |>.1 (by omega), pow_eq_zero_iff two_ne_zero |>.1 (by omega), h2.2⟩
  · obtain ⟨h3, h4, h5, h6, h7, hs⟩ := h2
    rw [h3, h4, h5, h6, h7] at h
    exact ⟨by linarith, hs⟩

theorem coloured_len : ∀ t ∈ evens ∪ odds, coloured t → len t ≤ 8 → 3 * len t - along t ^ 2 = 8 := by decide +kernel

/-- **A root of matter**: two thirds of its square length is outside colour, and it sees `32`, `4` and `108`. -/
theorem matter_root {x : Fin 8 → ℤ} (hx : x ∈ matter) : restSq (halve x) = 4 / 3 ∧ colourSq (halve x) = 2 / 3 ∧
    ∑ y ∈ neutral, pair (halve x) y ^ 4 = 32 ∧ ∑ y ∈ colourA2, pair (halve x) y ^ 4 = 4 ∧ ∑ y ∈ matter, pair (halve x) y ^ 4 = 108 := by
  have hE : x ∈ e8RootsDbl := (mem_filter.1 hx).1
  have h1 := (matter_space hE).1 hx
  have h2 := space_mem hE
  have h3 := root_len hE
  have h4 : len (space x) ≤ 8 := by nlinarith [sq_nonneg (x 3), sq_nonneg (x 4), sq_nonneg (x 5), sq_nonneg (x 6), sq_nonneg (x 7)]
  have h5 : 3 * len (space x) - along (space x) ^ 2 = 8 := coloured_len _ h2 h1 h4
  simp only [len, along, space] at h3 h5
  have q3 : (x 0 : ℚ) ^ 2 + (x 1 : ℚ) ^ 2 + (x 2 : ℚ) ^ 2 + ((x 3 : ℚ) ^ 2 + (x 4 : ℚ) ^ 2 + (x 5 : ℚ) ^ 2 + (x 6 : ℚ) ^ 2 + (x 7 : ℚ) ^ 2) = 8 := by exact_mod_cast h3
  have q5 : 3 * ((x 0 : ℚ) ^ 2 + (x 1 : ℚ) ^ 2 + (x 2 : ℚ) ^ 2) - ((x 0 : ℚ) + x 1 + x 2) ^ 2 = 8 := by exact_mod_cast h5
  have hc : colourSq (halve x) = 2 / 3 := by simp only [colourSq, halve]; linear_combination q5 / 12
  have hn : ∑ i, halve x i ^ 2 = 2 := by simp only [halve, Fin.sum_univ_eight]; linear_combination q3 / 4
  have hr : restSq (halve x) = 4 / 3 := by rw [restSq, hc, hn]; norm_num
  refine ⟨hr, hc, ?_, ?_, ?_⟩
  · rw [neutral_share, hr]; norm_num
  · rw [colour_share, hc]; norm_num
  · rw [matter_share, hr, hc, hn]; norm_num

/-- **Each of the six weights of `3 ⊕ 3̄` has 27 roots.** The weight of `x` is `((x₀ − x₁)/2, (x₁ − x₂)/2)`. -/
theorem weights : ∀ w ∈ ({(1, 0), (-1, 1), (0, -1), (-1, 0), (1, -1), (0, 1)} : Finset (ℤ × ℤ)), #{x ∈ matter | x 0 - x 1 = 2 * w.1 ∧ x 1 - x 2 = 2 * w.2} = 27 := by
  have h : ∀ w : ℤ × ℤ, #{x ∈ matter | x 0 - x 1 = 2 * w.1 ∧ x 1 - x 2 = 2 * w.2} =
      ∑ t ∈ evens ∪ odds, lying t * if coloured t ∧ t.1 - t.2.1 = 2 * w.1 ∧ t.2.1 - t.2.2 = 2 * w.2 then 1 else 0 := fun w => by
    rw [← root_count fun t => coloured t ∧ t.1 - t.2.1 = 2 * w.1 ∧ t.2.1 - t.2.2 = 2 * w.2]
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have hE := (mem_filter.1 h1).1
      exact ⟨hE, (matter_space hE).1 h1, h2⟩
    · rintro ⟨hE, h1, h2⟩
      exact ⟨(matter_space hE).2 h1, h2⟩
  intro w hw
  rw [h]
  revert w; decide +kernel

/-- **The centre of colour**: `78 + 81 + 81`. -/
theorem triality : #{x ∈ e8RootsDbl | (x 0 + x 1 + x 2) % 3 = 0} = 78 ∧ #{x ∈ e8RootsDbl | (x 0 + x 1 + x 2) % 3 = 1} = 81 ∧ #{x ∈ e8RootsDbl | (x 0 + x 1 + x 2) % 3 = 2} = 81 := by
  refine ⟨(root_count fun t => along t % 3 = 0).trans ?_, (root_count fun t => along t % 3 = 1).trans ?_, (root_count fun t => along t % 3 = 2).trans ?_⟩ <;> decide +kernel

end RH.NightLight.SectorShares

#print axioms RH.NightLight.SectorShares.neutral_share
#print axioms RH.NightLight.SectorShares.colour_share
#print axioms RH.NightLight.SectorShares.matter_share
#print axioms RH.NightLight.SectorShares.matter_root
#print axioms RH.NightLight.SectorShares.weights
#print axioms RH.NightLight.SectorShares.triality
