import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.LeechPlane
import Vendor.Whole.Dec24.PlaneJoins.WallPlane
import Vendor.Whole.Dec24.PlaneJoins.ZeroBoost
import Vendor.Whole.Dec24.PlaneJoins.BoostWick
import Vendor.Whole.Dec24.PackingJoins.KissingEight
import Vendor.Whole.Dec24.PackingJoins.KissingTwentyFour
import Vendor.Whole.Dec18.TurokCmHartnollMp.RootlessCount
import Vendor.Whole.Nov18.H4Fold.H4FoldClock
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.FoldUnfoldOperator
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.Viazovska_E8_Cascade_d8
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.CKMRV_Leech_Cascade_d24
import Vendor.Oct31.ThermoPacking
import Vendor.Nov02.EsTower

/-!
# The thesis's cascade, counted on the tree's lattices, and its fold as the neighbour step

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"

The thesis has a cascade 24 → 16 → 8 → 3+1 and a fold/unfold operator. Its Lean states them as numerals. The files
`LaminatedLadder` and `BianchiDimensionalLadder` of `intake/raw/thesis_lean_framework/Framework/Cascade/` have

  `def laminatedLadder : List Nat := [196560, 4320, 240, 24, 12, 6, 2]`
  `def laminatedDims : List Nat := [24, 16, 8, 4, 3, 2, 1]`
  `theorem leech_kissing : (196560 : Nat) = 240 * 7 * 9 * 13`
  `theorem barnes_wall_kissing : (4320 : Nat) = 240 * 18`
  `theorem e10_rank : 8 + 2 = (10 : ℕ)`

and these two files are in no built library, so the numerals are restated here, each with the lattice it counts. The fold operator is in the
build (`YMClosure.FoldUnfoldOperator`) and is used by name.

**One count for every code.**
* `signedWord`, `signedWords`, `mem_signedWords`: the signed forms of a binary word are the shortest integer vectors that
  reduce to it.
* **`roots_constrA_ncard`**: Construction A of any binary code of length `n` has `2n + 16 · #(words of weight 4)` roots.
* `sumFour_min`, **`sumFour_shell_ncard`**: for a code of minimum weight 8, the vectors of Construction A with coordinate sum
  divisible by 4 (Construction B) have no roots, and `4 C(n, 2) + 128 · #(words of weight 8)` minimal vectors.

**(a) The numbers.**
* **`laminated_ladder_counts`**: the thesis's list is the list of minimal vectors of Leech, Barnes–Wall, `E8`, `D₄`, `D₃`
  (face-centred cubic), the hexagonal lattice and `ℤ`. `ladder_kissing`: 240 and 196560 are the kissing numbers of
  dimensions 8 and 24. `built_numerals_are_counts`: so are the two numerals of the thesis that are in the build,
  `E8_minimal_vectors := 240` and `Leech_kissing_number := 196560`.
* `bw16`, `bw16_eq_lam`, **`bw16_min_ncard`**, `bw16_min`: the Barnes–Wall lattice of rank 16 from the tree's `RM(1, 4)`; no
  roots, 4320 minimal vectors.
* **`rank16_rung`**: that lattice lies inside `E8 ⊕ E8` and inside `D16⁺`, in the tree's own coordinates. They have 480
  roots each (`roots_rank16_480`), it has none. So the thesis's two numbers for rank 16 belong to one picture.
* `bw32_count`: the tree's `Θ_BW` is the rank-32 theta series (146880), not the rank-16 one (4320).
* **`three_rungs_roots`**: the roots of §4.4.1 on the lattices of the neighbour steps: 240; 480 and 480; 0, and 48 for Leech's
  neighbour. `leechQ_min_ncard`: 196560 there.

**(b) The ranks.** **`three_rungs_plus_plane`**: 8 + 2 = 10 with the lattice of the M-theory walls, 16 + 2 = 18 with
`E8 ⊕ E8` and `D16⁺` as one lattice, 24 + 2 = 26 with Leech and `N(A₁²⁴)` as one lattice.

**(c) The selection map.** **`rootless_rootful_map`**: 0 roots on one side, 48 on the other, no isometry at rank 24, and with
the plane added one map: a shear, the boost by 2, a shear.

**(d) The fold operator.**
* **`unfolded_is_boost`**: `eisensteinEigenvalue (p²) = p² + 1` is the trace of `p` times the step's boost, and its hole is the
  boost's hole. `ceiling_is_extremal`: `cuspidalCeilingSq q = (2√q)²`, the extremal hole.
* `folding_cost_sq`, **`folding_cost_two_forms`**, **`folding_cost_step`**: the cost is `(√q − 1)²` on eigenvalues and
  `(q − 1)²` on squares; at `q = p²` these are `(p − 1)²`, the gap of the step, and `((p − 1)(p + 1))²`.
* `eisLine`, `cuspPart`, **`massSplit`**, `unfoldP`, `foldP`: the typed `EisensteinCuspidalSplit` filled for every vector of
  masses, with the two projections. **`brandt_split`**, `fold_commutes`: at every level of the tree's
  `RH.EsTower.LevelData` the Brandt operators respect it.
* `fold_cost_le`, **`no_equivariant_fold`**: where the ceiling holds, a map that commutes with the Brandt operator and carries
  the photon into the cuspidal part is zero on it. `split167`, `fold167`, `unfold167`, **`split167_facts`**: all of it at 167,
  with the thesis's dimensions 1 and 14 as ranks.

**(e) The circle and the cut-and-project** (thesis §4.5.3: the extra dimensions "are the perpendicular block of the
cut-and-project").
* `fold_keeps_roots`: the fold `E8 → H₄` keeps all 240 roots apart.
* **`fold_step_boost`**, `golden_boost_trace3`, `fold_step_recursion`: the golden step of the fold acts on the hidden and
  visible squared lengths by the matrix `boostMat` of a neighbour step at `c = φ²`, of trace 3.
* `no_rational_golden_boost`, **`radius_and_fold`**: the step adds a plane and rescales it by a prime; the fold adds none, its
  golden step is an automorphism of `ℤ⁸`, and its boost is not the boost of any rational `c`.

Why it is here: it answers "so if my dimension reduction folding just string compactification?" as far as theorems do. The
thesis's numbers are counts on the lattices of the neighbour steps; its folding cost is the gap of the step's boost; and its
cut-and-project is a boost of the same form at `φ²`, inside `E8`, where the string reading has a boost at `p`, outside it.

Corrected from the sources: `FoldUnfoldOperator`'s closing note writes `(q + 1)² − 4q = (√q − 1)²`; the right side is
`(q − 1)²` (`folding_cost_two_forms`). Its `Fold` is described as carrying the Eisenstein sector into the cuspidal one; the
projection `foldP` is zero on that sector, and `no_equivariant_fold` says every map commuting with the Brandt operator
that lands there is.

Not here: that `bw16` is the only lattice of its kind, or is the densest stacking of the thesis's §4.4.4 (the names
"Barnes–Wall" and "laminated" are the classical ones, cited); a map from one rank of the cascade to a lower one; that gravity
is such a map. The reading of `boostU` as the radius of a circle is a reading.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Matrix Finset RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.CodeDescent RH.RootlessRungs

/- The grh-compact port makes `Classical.decEq` an instance; keep the computable ones. -/
attribute [local instance 10000] instDecidableEqFin Matrix.decidableEq ZMod.decidableEq Fintype.decidablePiFintype
  Int.instDecidableEq

/-! ## 1. One count for every code -/

section Count

variable {n k : ℕ}

/-- The word `w` with signs: `−1` on `T`, `1` on the rest of the word, `0` off it. -/
def signedWord (w : Fin n → ZMod 2) (T : Finset (Fin n)) : Fin n → ℤ :=
  fun i => if w i = 0 then 0 else if i ∈ T then -1 else 1

/-- All signed forms of a word. -/
def signedWords (w : Fin n → ZMod 2) : Finset (Fin n → ℤ) := (supp w).powerset.image (signedWord w)

theorem mem_supp {w : Fin n → ZMod 2} {i : Fin n} : i ∈ supp w ↔ w i ≠ 0 := by simp [supp]

theorem zmod2_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by revert a; decide

/-- **The signed forms of `w` are the shortest integer vectors that reduce to `w`**: `y ≡ w (mod 2)` and
`y · y = wt w`. -/
theorem mem_signedWords {w : Fin n → ZMod 2} {y : Fin n → ℤ} :
    y ∈ signedWords w ↔ redN n y = w ∧ y ⬝ᵥ y = wt w := by
  constructor
  · intro h
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 h
    constructor
    · funext i
      rw [redN_apply]
      unfold signedWord
      split_ifs with h0 h1
      · rw [h0]; rfl
      · rw [zmod2_ne_zero h0]; decide
      · rw [zmod2_ne_zero h0]; decide
    · rw [wt_eq_sum_val, dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold signedWord
      split_ifs with h0 h1
      · rw [h0]; rfl
      · rw [zmod2_ne_zero h0]; decide
      · rw [zmod2_ne_zero h0]; decide
  · rintro ⟨rfl, hy⟩
    have hle : ∀ i ∈ (univ : Finset (Fin n)), (((redN n y i).val : ℕ) : ℤ) ≤ y i * y i :=
      fun i _ => val_le_sq (y i)
    have hsum : ∑ i, (((redN n y i).val : ℕ) : ℤ) = ∑ i, y i * y i := by
      rw [wt_eq_sum_val] at hy
      push_cast at hy
      exact hy.symm
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
    refine Finset.mem_image.2 ⟨univ.filter fun i => y i = -1, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro i hi
      rw [mem_supp, redN_apply, (Finset.mem_filter.1 hi).2]
      decide
    · funext i
      have hi := heq i (Finset.mem_univ i)
      simp only [signedWord, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h0 : redN n y i = 0
      · rw [if_pos h0]
        rw [h0, ZMod.val_zero] at hi
        exact (mul_self_eq_zero.1 (by simpa using hi.symm)).symm
      · rw [if_neg h0]
        rw [zmod2_ne_zero h0] at hi
        have h1 : y i * y i = 1 := by rw [← hi]; rfl
        rcases mul_self_eq_one_iff.1 h1 with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num

theorem signedWord_injOn (w : Fin n → ZMod 2) :
    Set.InjOn (signedWord w) (↑(supp w).powerset : Set (Finset (Fin n))) := by
  intro T hT T' hT' h
  rw [Finset.mem_coe, Finset.mem_powerset] at hT hT'
  ext i
  have hi := congrFun h i
  simp only [signedWord] at hi
  by_cases h0 : w i = 0
  · exact ⟨fun h1 => absurd h0 (mem_supp.1 (hT h1)), fun h1 => absurd h0 (mem_supp.1 (hT' h1))⟩
  · rw [if_neg h0, if_neg h0] at hi
    by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ T' <;> simp [h1, h2] at hi ⊢

theorem card_signedWords (w : Fin n → ZMod 2) : (signedWords w).card = 2 ^ wt w := by
  rw [signedWords, Finset.card_image_of_injOn (signedWord_injOn w), Finset.card_powerset, ← wt_eq_card_supp]

theorem sum_signedWord (w : Fin n → ZMod 2) {T : Finset (Fin n)} (hT : T ⊆ supp w) :
    ∑ i, signedWord w T i = wt w - 2 * (T.card : ℤ) := by
  have h : ∀ i, signedWord w T i = (if w i ≠ 0 then 1 else 0) - 2 * (if i ∈ T then 1 else 0) := by
    intro i
    unfold signedWord
    by_cases h0 : w i = 0
    · have : i ∉ T := fun h1 => mem_supp.1 (hT h1) h0
      simp [h0, this]
    · by_cases h1 : i ∈ T <;> simp [h0, h1]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_boole, wt]
  simp

/-- Of the 256 signed forms of a word of weight 8, half have coordinate sum divisible by 4. -/
theorem card_signedWords_four {w : Fin n → ZMod 2} (hw : wt w = 8) :
    ((signedWords w).filter fun y => (4 : ℤ) ∣ ∑ i, y i).card = 128 := by
  rw [← RH.LeechLattice.card_even_subsets (supp w) hw, signedWords, Finset.filter_image,
    Finset.card_image_of_injOn ((signedWord_injOn w).mono (by
      rw [Finset.coe_subset]; exact Finset.filter_subset _ _))]
  congr 1
  refine Finset.filter_congr fun T hT => ?_
  rw [sum_signedWord w (Finset.mem_powerset.1 hT), hw, ← Int.even_coe_nat, even_iff_two_dvd]
  omega

/-- `y · y ≡ wt (y mod 2) (mod 4)`. -/
theorem four_dvd_dot_sub_wt (y : Fin n → ℤ) : (4 : ℤ) ∣ y ⬝ᵥ y - wt (redN n y) := by
  rw [wt_eq_sum_val, dotProduct]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [redN_apply]
  rcases Int.even_or_odd' (y i) with ⟨c, h | h⟩
  · rw [h]
    refine ⟨c * c, ?_⟩
    have : ((2 * c : ℤ) : ZMod 2) = 0 := by push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    rw [this, ZMod.val_zero]
    push_cast
    ring
  · rw [h]
    refine ⟨c * c + c, ?_⟩
    have : ((2 * c + 1 : ℤ) : ZMod 2) = 1 := by
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    rw [this, show (1 : ZMod 2).val = 1 from rfl]
    push_cast
    ring

/-- The words of weight `m` of length `n`. -/
theorem card_wt (m : ℕ) : (univ.filter fun w : Fin n → ZMod 2 => wt w = m).card = n.choose m := by
  rw [← Finset.card_fin n, ← Finset.card_powersetCard, Finset.card_fin]
  refine Finset.card_nbij' (fun w => supp w) (fun T i => if i ∈ T then 1 else 0) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hw⟩
  · intro T hT
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← hT.2, wt]
    congr 1
    ext i
    simp
  · intro w _
    funext i
    by_cases h : w i = 0
    · simp [mem_supp, h]
    · simp [mem_supp, zmod2_ne_zero h]
  · intro T _
    ext i
    simp [mem_supp]

theorem signedWords_disjoint {w w' : Fin n → ZMod 2} (h : w ≠ w') : Disjoint (signedWords w) (signedWords w') :=
  Finset.disjoint_left.2 fun _ h1 h2 => h ((mem_signedWords.1 h1).1.symm.trans (mem_signedWords.1 h2).1)

/-- The vectors of `ℤⁿ` with `z · z = m`, for `m < 4`, as a finite set. -/
def intShell (n m : ℕ) : Finset (Fin n → ℤ) := (univ.filter fun w : Fin n → ZMod 2 => wt w = m).biUnion signedWords

theorem mem_intShell {m : ℕ} (hm : m < 4) {z : Fin n → ℤ} : z ∈ intShell n m ↔ z ⬝ᵥ z = m := by
  simp only [intShell, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_signedWords]
  constructor
  · rintro ⟨w, rfl, -, h⟩
    exact h
  · intro h
    have h1 := wt_le_dot z
    have h2 := four_dvd_dot_sub_wt z
    have h3 : wt (redN n z) = m := by omega
    exact ⟨_, h3, rfl, by rw [h, h3]⟩

/-- **The short shells of `ℤⁿ`**: `2ᵐ C(n, m)` vectors with `z · z = m`, for `m < 4`. -/
theorem card_intShell (n m : ℕ) : (intShell n m).card = n.choose m * 2 ^ m := by
  rw [intShell, Finset.card_biUnion fun w _ w' _ h => signedWords_disjoint h, ← card_wt (n := n) m,
    Finset.sum_congr rfl fun w hw => by rw [card_signedWords, (Finset.mem_filter.1 hw).2], Finset.sum_const,
    smul_eq_mul]

theorem dblV_injective : Function.Injective (dblV (n := n)) := fun y y' h => funext fun i => by
  have := congrFun h i
  simp only [dblV] at this
  omega

theorem redN_dblV (z : Fin n → ℤ) : redN n (dblV z) = 0 := by
  funext i
  rw [redN_apply, dblV]
  push_cast
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  rfl

theorem exists_dblV {y : Fin n → ℤ} (h : redN n y = 0) : ∃ z, y = dblV z := by
  have h2 : ∀ i, (2 : ℤ) ∣ y i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (congrFun h i)
  choose z hz using h2
  exact ⟨z, funext hz⟩

theorem dblV_dot_dblV (z : Fin n → ℤ) : dblV z ⬝ᵥ dblV z = 4 * (z ⬝ᵥ z) := by
  rw [dblV_dot, dot_dblV]
  ring

variable (gen : Matrix (Fin k) (Fin n) (ZMod 2))

theorem mem_constrA_iff {y : Fin n → ℤ} : y ∈ constrA gen ↔ ∃ v, v ᵥ* gen = redN n y := Iff.rfl

/-- The number of words of weight `m` of the code, counted by messages. -/
def wordCount (m : ℕ) : ℕ := (univ.filter fun v : Fin k → ZMod 2 => wt (v ᵥ* gen) = m).card

variable {gen}

/-- **The roots of Construction A, for every binary code**: `2n` of the frame `±2eᵢ`, and 16 signed forms of each word
of weight 4. No hypothesis on the weights of the code. -/
theorem roots_constrA_ncard (hinj : Function.Injective fun v : Fin k → ZMod 2 => v ᵥ* gen) :
    {y : Fin n → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4}.ncard = 2 * n + 16 * wordCount gen 4 := by
  have hset : {y : Fin n → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4} =
      ↑((intShell n 1).image dblV ∪
        (univ.filter fun v : Fin k → ZMod 2 => wt (v ᵥ* gen) = 4).biUnion fun v => signedWords (v ᵥ* gen)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_signedWords]
    constructor
    · rintro ⟨⟨v, hv⟩, h4⟩
      replace hv : v ᵥ* gen = redN n y := hv
      have h1 := wt_le_dot y
      have h2 := four_dvd_dot_sub_wt y
      by_cases h0 : wt (redN n y) = 0
      · left
        have hr : redN n y = 0 := by
          funext i
          by_contra hne
          rw [wt, Finset.card_eq_zero] at h0
          have : i ∈ (∅ : Finset (Fin n)) := by rw [← h0]; simpa using hne
          simp at this
        obtain ⟨z, rfl⟩ := exists_dblV hr
        rw [dblV_dot_dblV] at h4
        exact ⟨z, (mem_intShell (by norm_num)).2 (by push_cast; linarith), rfl⟩
      · right
        have h3 : wt (redN n y) = 4 := by omega
        exact ⟨v, by rw [hv]; exact h3, hv.symm, by rw [hv, h3, h4]; norm_num⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨v, hv, hy, h4⟩)
      · refine ⟨(mem_constrA_iff gen).2 ⟨0, by rw [redN_dblV, Matrix.zero_vecMul]⟩, ?_⟩
        rw [dblV_dot_dblV, (mem_intShell (by norm_num)).1 hz]
        norm_num
      · exact ⟨(mem_constrA_iff gen).2 ⟨v, hy.symm⟩, by rw [h4, hv]; norm_num⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ dblV_injective,
    card_intShell, Finset.card_biUnion fun v _ v' _ h => signedWords_disjoint fun h' => h (hinj h'),
    Finset.sum_congr rfl fun v hv => by rw [card_signedWords, (Finset.mem_filter.1 hv).2], Finset.sum_const,
    smul_eq_mul, Nat.choose_one_right, wordCount]
  · ring
  · rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.1 h2
    have h3 := (mem_signedWords.1 hy).1
    rw [redN_dblV] at h3
    have h4 := (Finset.mem_filter.1 hv).2
    rw [← h3] at h4
    simp [wt] at h4

/-- **Construction B has no roots and no vector shorter than 8**, for a code of minimum weight 8: in
`{y ∈ L_C : 4 ∣ Σ y}` (`RH.RootlessRungs.sumFour`) every nonzero vector has `y · y ≥ 8`. -/
theorem sumFour_min (hmin : ∀ v : Fin k → ZMod 2, v ≠ 0 → 8 ≤ wt (v ᵥ* gen)) {y : Fin n → ℤ}
    (hy : y ∈ sumFour (constrA gen)) (h0 : y ≠ 0) : 8 ≤ y ⬝ᵥ y := by
  obtain ⟨⟨v, hv⟩, hs⟩ := hy
  replace hv : v ᵥ* gen = redN n y := hv
  by_cases hv0 : v = 0
  · rw [hv0, Matrix.zero_vecMul] at hv
    obtain ⟨z, rfl⟩ := exists_dblV hv.symm
    rw [sum_dblV] at hs
    have h2 := two_dvd_sum_sub_dot z
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact h0 (funext fun i => by simp [dblV])
    have hpos : 0 < z ⬝ᵥ z :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        fun h => hz0 (dotProduct_self_eq_zero.1 h.symm)
    rw [dblV_dot_dblV]
    omega
  · have h1 := hmin v hv0
    rw [hv] at h1
    have h2 := wt_le_dot y
    omega

/-- **The minimal vectors of Construction B**, for a code of minimum weight 8: `4 C(n, 2)` of shape `(±2², 0)`, and 128
signed forms of each word of weight 8. -/
theorem sumFour_shell_ncard (hinj : Function.Injective fun v : Fin k → ZMod 2 => v ᵥ* gen)
    (hmin : ∀ v : Fin k → ZMod 2, v ≠ 0 → 8 ≤ wt (v ᵥ* gen)) :
    {y : Fin n → ℤ | y ∈ sumFour (constrA gen) ∧ y ⬝ᵥ y = 8}.ncard = 4 * n.choose 2 + 128 * wordCount gen 8 := by
  have hset : {y : Fin n → ℤ | y ∈ sumFour (constrA gen) ∧ y ⬝ᵥ y = 8} =
      ↑((intShell n 2).image dblV ∪ (univ.filter fun v : Fin k → ZMod 2 => wt (v ᵥ* gen) = 8).biUnion
        fun v => (signedWords (v ᵥ* gen)).filter fun y => (4 : ℤ) ∣ ∑ i, y i) := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_signedWords]
    constructor
    · rintro ⟨⟨⟨v, hv⟩, hs⟩, h8⟩
      replace hv : v ᵥ* gen = redN n y := hv
      by_cases hv0 : v = 0
      · left
        rw [hv0, Matrix.zero_vecMul] at hv
        obtain ⟨z, rfl⟩ := exists_dblV hv.symm
        rw [dblV_dot_dblV] at h8
        exact ⟨z, (mem_intShell (by norm_num)).2 (by push_cast; linarith), rfl⟩
      · right
        have h1 := hmin v hv0
        rw [hv] at h1
        have h2 := wt_le_dot y
        have h3 : wt (redN n y) = 8 := by omega
        exact ⟨v, by rw [hv]; exact h3, ⟨hv.symm, by rw [hv, h3, h8]; norm_num⟩, hs⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨v, hv, ⟨hy, h8⟩, hs⟩)
      · have hz2 := (mem_intShell (by norm_num)).1 hz
        refine ⟨⟨(mem_constrA_iff gen).2 ⟨0, by rw [redN_dblV, Matrix.zero_vecMul]⟩, ?_⟩, ?_⟩
        · rw [sum_dblV]
          have h2 := two_dvd_sum_sub_dot z
          push_cast at hz2
          omega
        · rw [dblV_dot_dblV, hz2]
          norm_num
      · exact ⟨⟨(mem_constrA_iff gen).2 ⟨v, hy.symm⟩, hs⟩, by rw [h8, hv]; norm_num⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ dblV_injective,
    card_intShell, Finset.card_biUnion fun v _ v' _ h =>
      Finset.disjoint_filter_filter (signedWords_disjoint fun h' => h (hinj h')),
    Finset.sum_congr rfl fun v hv => card_signedWords_four (Finset.mem_filter.1 hv).2, Finset.sum_const,
    smul_eq_mul, wordCount]
  · ring
  · rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.1 h2
    have h3 := (mem_signedWords.1 (Finset.mem_filter.1 hy).1).1
    rw [redN_dblV] at h3
    have h4 := (Finset.mem_filter.1 hv).2
    rw [← h3] at h4
    simp [wt] at h4

/-- The shells of a lattice in `ℚⁿ` for `½ x · y` are the integer shells. -/
theorem shell_toQ_ncard (A : AddSubgroup (Fin n → ℤ)) (m : ℤ) :
    {q : Fin n → ℚ | q ∈ A.map (RH.D16Rung.toQ n) ∧ halfDot n q q = m}.ncard =
      {y : Fin n → ℤ | y ∈ A ∧ y ⬝ᵥ y = 2 * m}.ncard := by
  rw [← Set.ncard_image_of_injective _ (RH.D16Rung.toQ_injective (n := n))]
  congr 1
  ext q
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    rw [halfDot_toQ] at h
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    have : ((y ⬝ᵥ y : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rw [halfDot_toQ, h]
    push_cast
    ring

end Count

/-! ## 2. The rungs of the direct-sum tower: 240, 480, 480, 48 -/

theorem hamGen_inj : Function.Injective fun v : Fin 4 → ZMod 2 => v ᵥ* hamGen := by decide +kernel

theorem H2_inj : Function.Injective fun v : Fin 8 → ZMod 2 => v ᵥ* H2 := by
  have h0 : ∀ v : Fin 8 → ZMod 2, v ᵥ* H2 = 0 → v = 0 := by decide +kernel
  intro v v' h
  exact sub_eq_zero.1 (h0 _ (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.2 h))

theorem d16_inj : Function.Injective fun v : Fin 8 → ZMod 2 => v ᵥ* d16Gen := by
  intro v v' h
  have h2 := congrArg (· ᵥ* d16R) h
  simpa only [Matrix.vecMul_vecMul, d16_R, Matrix.vecMul_one] using h2

theorem ham_words : wordCount hamGen 4 = 14 := by decide +kernel
theorem H2_words : wordCount H2 4 = 28 := by decide +kernel
theorem d16_words : wordCount d16Gen 4 = 28 := by decide +kernel

/-- **480, twice**: Construction A of Hamming `⊕` Hamming (`E8 ⊕ E8`) and of `d₁₆⁺` (`D16⁺`) each has
`480 = 32 + 16 · 28` roots. -/
theorem roots_rank16_480 :
    {y : Fin 16 → ℤ | y ∈ constrA H2 ∧ y ⬝ᵥ y = 4}.ncard = 480 ∧
      {y : Fin 16 → ℤ | y ∈ constrA d16Gen ∧ y ⬝ᵥ y = 4}.ncard = 480 := by
  constructor
  · rw [roots_constrA_ncard H2_inj, H2_words]
  · rw [roots_constrA_ncard d16_inj, d16_words]

/-! ## 3. The Barnes–Wall rung -/

/-- The generator matrix of `RM(1, 4)`: the all-ones word and the four coordinate functions. -/
def rm14 : Matrix (Fin 5) (Fin 16) (ZMod 2) :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
     0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1;
     0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]

/-- It is the tree's `RH.CodeDescent.affGen 4`, the code of the fourth tensor power of the hole. -/
theorem affGen_four : affGen 4 = rm14 := by decide +kernel

/-- **The Barnes–Wall lattice of rank 16**, by Construction B: the vectors of `Λ₄` (Construction A of `RM(1, 4)`) whose
coordinate sum is divisible by 4, with the form `½ x · y`. -/
def bw16 : AddSubgroup (Fin 16 → ℤ) := sumFour (constrA rm14)

/-- It is cut from the fourth rung of the tower of holes `RH.CodeDescent.lam`. -/
theorem bw16_eq_lam : bw16 = sumFour (lam 4) := by
  rw [lam, affGen_four]
  rfl

theorem rm14_min : ∀ v : Fin 5 → ZMod 2, v ≠ 0 → 8 ≤ wt (v ᵥ* rm14) := by decide +kernel
theorem rm14_inj : Function.Injective fun v : Fin 5 → ZMod 2 => v ᵥ* rm14 := by decide +kernel
theorem rm14_words : wordCount rm14 8 = 30 := by decide +kernel

/-- **4320**: the minimal vectors of the Barnes–Wall lattice, `480` of shape `(±2², 0¹⁴)` and `30 · 128 = 3840` of shape
`(±1⁸, 0⁸)`. -/
theorem bw16_min_ncard : {y : Fin 16 → ℤ | y ∈ bw16 ∧ y ⬝ᵥ y = 8}.ncard = 4320 := by
  rw [bw16, sumFour_shell_ncard rm14_inj rm14_min, rm14_words]
  decide

/-- It has no roots, and no nonzero vector with `y · y < 8`. -/
theorem bw16_min {y : Fin 16 → ℤ} (hy : y ∈ bw16) (h0 : y ≠ 0) : 8 ≤ y ⬝ᵥ y := sumFour_min rm14_min hy h0

/-- `RM(1, 4)` in the rows of Hamming `⊕` Hamming. -/
def rmInH2 : Matrix (Fin 5) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 0, 1, 0, 0, 0;
     0, 1, 0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0, 0, 0]

/-- `RM(1, 4)` in the rows of `d₁₆⁺`. -/
def rmInD16 : Matrix (Fin 5) (Fin 8) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1;
     0, 1, 1, 0, 0, 1, 1, 0;
     0, 0, 1, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 1, 0, 1, 0]

theorem rm14_eq_H2 : rm14 = rmInH2 * H2 := by decide +kernel
theorem rm14_eq_d16 : rm14 = rmInD16 * d16Gen := by decide +kernel

/-- **The Barnes–Wall lattice sits inside both rootful lattices of rank 16**, `E8 ⊕ E8` and `D16⁺`, in the tree's own
coordinates. -/
theorem bw16_le : bw16 ≤ constrA H2 ⊓ constrA d16Gen := by
  intro y hy
  have h : redN 16 y ∈ rowCode rm14 := hy.1
  refine ⟨?_, ?_⟩
  · show redN 16 y ∈ rowCode H2
    rw [rm14_eq_H2] at h
    exact RH.PrimeLadder.rowCode_mul_le _ _ h
  · show redN 16 y ∈ rowCode d16Gen
    rw [rm14_eq_d16] at h
    exact RH.PrimeLadder.rowCode_mul_le _ _ h


/-! ## 4. The ladder's numbers, on lattices -/

/-- `240` on the `E8` of the neighbour steps (`RH.AbsoluteShtuka.e8`). -/
theorem e8_roots_ncard : {q : Fin 8 → ℚ | q ∈ e8 ∧ halfDot 8 q q = 2}.ncard = 240 := by
  have h := shell_toQ_ncard cA 2
  have h2 := units_tower.2.2.2
  rw [lam_three] at h2
  exact (by exact_mod_cast h : {q : Fin 8 → ℚ | q ∈ e8 ∧ halfDot 8 q q = 2}.ncard = _).trans h2

/-- **The laminated ladder, counted.** The thesis's list `[196560, 4320, 240, 24, 12, 6, 2]` is the list of minimal
vectors of Leech, Barnes–Wall, `E8`, `D₄`, the face-centred cubic lattice `D₃`, the hexagonal lattice and `ℤ`. -/
theorem laminated_ladder_counts :
    [RH.LeechLattice.leechMin.ncard,
      {y : Fin 16 → ℤ | y ∈ bw16 ∧ y ⬝ᵥ y = 8}.ncard,
      {y | y ∈ lam 3 ∧ y ⬝ᵥ y = 4}.ncard,
      {y | y ∈ lam 2 ∧ y ⬝ᵥ y = 2}.ncard,
      {v : ℤ × ℤ × ℤ | Thermo47.nrm v = 2 ∧ Thermo47.ssum v % 2 = 0}.ncard,
      {p : ℤ × ℤ | Thermo47.Nhex p = 1}.ncard,
      {y | y ∈ lam 0 ∧ y ⬝ᵥ y = 1}.ncard] = [196560, 4320, 240, 24, 12, 6, 2] := by
  have h3 : {v : ℤ × ℤ × ℤ | Thermo47.nrm v = 2 ∧ Thermo47.ssum v % 2 = 0} = ↑(Thermo47.D3shell 2) := by
    ext v
    exact (Thermo47.mem_D3shell_vendored 2 (by norm_num) v).symm
  have h2 : {p : ℤ × ℤ | Thermo47.Nhex p = 1} = ↑(Thermo47.A2shell 1) := by
    ext p
    exact (Thermo47.mem_A2shell_vendored 1 (by norm_num) p).symm
  rw [RH.LeechLattice.leechMin_ncard, bw16_min_ncard, units_tower.2.2.2, units_tower.2.2.1, h3, h2,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Thermo47.theta_D3_2_vendored, Thermo47.theta_A2_1_vendored,
    units_tower.1]

/-- **The two ends that are kissing numbers of their dimension**: 240 in dimension 8 and 196560 in dimension 24 are the
largest possible, and the lattices of the ladder attain them. -/
theorem ladder_kissing :
    SpherePacking.kissingNumber 8 = ({y | y ∈ lam 3 ∧ y ⬝ᵥ y = 4}.ncard : ℕ∞) ∧
      SpherePacking.kissingNumber 24 = (RH.LeechLattice.leechMin.ncard : ℕ∞) := by
  refine ⟨?_, RH.PackingJoins.kissingNumber_twentyFour_eq_leechMin⟩
  rw [units_tower.2.2.2, RH.PackingJoins.kissingNumber_eight]
  rfl

/-- **The thesis's two built numerals are these counts**: `E8_minimal_vectors := 240` and `Leech_kissing_number := 196560`
are the root count of `E8` and the number of minimal vectors of Leech, and the kissing numbers of dimensions 8 and 24. -/
theorem built_numerals_are_counts :
    Framework.YMClosure.Viazovska_E8_Cascade_d8.E8_minimal_vectors = {y | y ∈ lam 3 ∧ y ⬝ᵥ y = 4}.ncard ∧
      Framework.YMClosure.CKMRV_Leech_Cascade_d24.Leech_kissing_number = RH.LeechLattice.leechMin.ncard ∧
      (Framework.YMClosure.Viazovska_E8_Cascade_d8.E8_minimal_vectors : ℕ∞) = SpherePacking.kissingNumber 8 ∧
      (Framework.YMClosure.CKMRV_Leech_Cascade_d24.Leech_kissing_number : ℕ∞) = SpherePacking.kissingNumber 24 := by
  have h8 : Framework.YMClosure.Viazovska_E8_Cascade_d8.E8_minimal_vectors = {y | y ∈ lam 3 ∧ y ⬝ᵥ y = 4}.ncard :=
    units_tower.2.2.2.symm
  have h24 : Framework.YMClosure.CKMRV_Leech_Cascade_d24.Leech_kissing_number = RH.LeechLattice.leechMin.ncard :=
    RH.LeechLattice.leechMin_ncard.symm
  exact ⟨h8, h24, by rw [h8, ladder_kissing.1], by rw [h24, ladder_kissing.2]⟩

theorem golay_roots_ncard :
    {q : Fin 24 → ℚ | q ∈ latA RH.LeechLattice.golayLeech ∧ halfDot 24 q q = 2}.ncard = 48 := by
  have h := shell_toQ_ncard (constrA RH.LeechLattice.golayLeech) 2
  exact (by exact_mod_cast h :
    {q : Fin 24 → ℚ | q ∈ latA RH.LeechLattice.golayLeech ∧ halfDot 24 q q = 2}.ncard = _).trans
      RH.LeechLattice.constrA_golayLeech_roots

theorem leechQ_roots : {q : Fin 24 → ℚ | q ∈ leechQ ∧ halfDot 24 q q = 2} = ∅ := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hq h
  have h0 : q ≠ 0 := by
    rintro rfl
    simp at h
  have := leechQ_min hq h0
  linarith

/-- `196560` on the Leech lattice of the neighbour step. -/
theorem leechQ_min_ncard : {q : Fin 24 → ℚ | q ∈ leechQ ∧ halfDot 24 q q = 4}.ncard = 196560 := by
  have hinj : Function.Injective fun x : Fin 24 → ℤ => (2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x := fun x x' h =>
    RH.D16Rung.toQ_injective (smul_right_injective _ (by norm_num : (2 : ℚ)⁻¹ ≠ 0) h)
  rw [← RH.LeechLattice.leechMin_ncard, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext q
  constructor
  · rintro ⟨hq, h⟩
    obtain ⟨x, hx, rfl⟩ := mem_leechQ.1 hq
    rw [halfDot_leechQ] at h
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    have : ((x ⬝ᵥ x : ℤ) : ℚ) = ((32 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨mem_leechQ.2 ⟨x, hx, rfl⟩, ?_⟩
    show halfDot 24 ((2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x) ((2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x) = 4
    rw [halfDot_leechQ, h]
    norm_num

/-- **The three rungs of the thesis's §4.4.1, counted on the lattices of the neighbour steps** (norm 2 for `½ x · y`):
240 roots for `E8`, 480 for `E8 ⊕ E8` and 480 for `D16⁺`, 0 for Leech; and Leech's neighbour `N(A₁²⁴)` has 48. -/
theorem three_rungs_roots :
    {q : Fin 8 → ℚ | q ∈ e8 ∧ halfDot 8 q q = 2}.ncard = 240 ∧
      {q : Fin 16 → ℚ | q ∈ latA H2 ∧ halfDot 16 q q = 2}.ncard = 480 ∧
      {q : Fin 16 → ℚ | q ∈ latA d16Gen ∧ halfDot 16 q q = 2}.ncard = 480 ∧
      {q : Fin 24 → ℚ | q ∈ leechQ ∧ halfDot 24 q q = 2}.ncard = 0 ∧
      {q : Fin 24 → ℚ | q ∈ latA RH.LeechLattice.golayLeech ∧ halfDot 24 q q = 2}.ncard = 48 := by
  refine ⟨e8_roots_ncard, ?_, ?_, by rw [leechQ_roots, Set.ncard_empty], golay_roots_ncard⟩
  · have h := shell_toQ_ncard (constrA H2) 2
    exact (by exact_mod_cast h : {q : Fin 16 → ℚ | q ∈ latA H2 ∧ halfDot 16 q q = 2}.ncard = _).trans roots_rank16_480.1
  · have h := shell_toQ_ncard (constrA d16Gen) 2
    exact (by exact_mod_cast h :
      {q : Fin 16 → ℚ | q ∈ latA d16Gen ∧ halfDot 16 q q = 2}.ncard = _).trans roots_rank16_480.2

/-- **The two rank-16 numbers of the thesis, 480 and 4320, in one place.** The Barnes–Wall lattice lies in `E8 ⊕ E8` and
in `D16⁺`; they have 480 roots each, it has none, and its 4320 minimal vectors are vectors of both of norm 4. -/
theorem rank16_rung :
    bw16 ≤ constrA H2 ⊓ constrA d16Gen ∧
      {y : Fin 16 → ℤ | y ∈ constrA H2 ∧ y ⬝ᵥ y = 4}.ncard = 480 ∧
      {y : Fin 16 → ℤ | y ∈ constrA d16Gen ∧ y ⬝ᵥ y = 4}.ncard = 480 ∧
      {y : Fin 16 → ℤ | y ∈ bw16 ∧ y ⬝ᵥ y = 4} = ∅ ∧
      {y : Fin 16 → ℤ | y ∈ bw16 ∧ y ⬝ᵥ y = 8}.ncard = 4320 := by
  refine ⟨bw16_le, roots_rank16_480.1, roots_rank16_480.2, ?_, bw16_min_ncard⟩
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hy h
  have h0 : y ≠ 0 := by
    rintro rfl
    simp at h
  have := bw16_min hy h0
  omega

open RH.LeechLock (ThetaBW) in
/-- **The other Barnes–Wall number**: the tree's `Θ_BW` is the theta series at rank 32, not 16. Its `q²` coefficient
146880 is the count of norm-4 vectors of the rootless rank-32 lattice. -/
theorem bw32_count :
    (({z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 32}.ncard : ℕ) : ℂ) = (UpperHalfPlane.qExpansion 1 ThetaBW).coeff 2 ∧
      {z : Fin 32 → ℤ | z ∈ L32rm ∧ z ⬝ᵥ z = 32}.ncard = 146880 :=
  ⟨RH.RootlessCount.rm_theta_two.2, RH.RootlessCount.rm_shell_ncard⟩

/-! ## 5. The ranks: each rung plus the plane -/

theorem finrank_plus_plane (n : ℕ) : Module.finrank ℚ ((Fin n → ℚ) × ℚ × ℚ) = n + 2 := by simp

/-- **The three rungs plus the plane**: `8 + 2 = 10`, `16 + 2 = 18`, `24 + 2 = 26`, each with its lattice. At 10,
`E8 ⊕ U` is the lattice of the M-theory walls. At 18, `D16⁺ ⊕ U` and `E8 ⊕ E8 ⊕ U` are isometric while `D16⁺` and
`E8 ⊕ E8` are not. At 26, the same for Leech and `N(A₁²⁴)`. -/
theorem three_rungs_plus_plane :
    (Module.finrank ℚ ((Fin 8 → ℚ) × ℚ × ℚ) = 8 + 2 ∧ 8 + 2 = (10 : ℕ) ∧
        (plusU intLat).map wallMap.toAddMonoidHom = wallLat ∧
        ∀ X Y, RH.WallLattice.pair (wallMap X) (wallMap Y) = formU cartanQ X Y) ∧
      (Module.finrank ℚ ((Fin 16 → ℚ) × ℚ × ℚ) = 16 + 2 ∧ 16 + 2 = (18 : ℕ) ∧
        IsIsomU (halfDot 16) (latA d16Gen) (latA H2) ∧ ¬ IsIsom (latA d16Gen) (latA H2)) ∧
      (Module.finrank ℚ ((Fin 24 → ℚ) × ℚ × ℚ) = 24 + 2 ∧ 24 + 2 = (26 : ℕ) ∧
        IsIsomU (halfDot 24) leechQ (latA RH.LeechLattice.golayLeech) ∧
        ¬ IsIsom (latA RH.LeechLattice.golayLeech) leechQ) :=
  ⟨⟨finrank_plus_plane 8, rfl, map_wallMap, pair_wallMap⟩,
    ⟨finrank_plus_plane 16, rfl, e8e8_d16_one_lattice.1, e8e8_d16_one_lattice.2.2⟩,
    ⟨finrank_plus_plane 24, rfl, leech_one_lattice.1, leech_one_lattice.2.2⟩⟩

/-! ## 6. The map between the rootless rung and a rootful one -/

/-- **The thesis's "additional selection or dynamical map"** (§4.4.1): Leech has 0 roots, `N(A₁²⁴)` has 48, no isometry
of `ℚ²⁴` joins them, and with the plane added one map does, in both directions: the shear by `2e₁`, the boost by 2, the
shear by half of `(−3, 1, …, 1)`. -/
theorem rootless_rootful_map :
    {q : Fin 24 → ℚ | q ∈ leechQ ∧ halfDot 24 q q = 2}.ncard = 0 ∧
      {q : Fin 24 → ℚ | q ∈ latA RH.LeechLattice.golayLeech ∧ halfDot 24 q q = 2}.ncard = 48 ∧
      ¬ IsIsom (latA RH.LeechLattice.golayLeech) leechQ ∧
      (plusU leechQ).map (shearE (halfDot 24) ((2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 (RH.LeechLattice.leechM 23)) ∘ₗ
          boostU 2 ∘ₗ shearF (halfDot 24) (RH.D16Rung.toQ 24 leechY)).toAddMonoidHom =
        plusU (latA RH.LeechLattice.golayLeech) ∧
      (plusU (latA RH.LeechLattice.golayLeech)).map (nbrIsoInv (halfDot 24) 2
          (RH.D16Rung.toQ 24 (RH.LeechLattice.leechM 23)) (RH.D16Rung.toQ 24 leechY)).toAddMonoidHom = plusU leechQ :=
  ⟨three_rungs_roots.2.2.2.1, golay_roots_ncard, leech_not_isIsom, leech_rank26.1, leech_rank26.2.1⟩

/-! ## 7. The fold operator's numbers are the step's -/

section FoldNumbers

open Real YMClosure.FoldUnfoldOperator

theorem eis_cast (q : ℕ) : ((eisensteinEigenvalue q : ℕ) : ℝ) = q + 1 := by
  unfold eisensteinEigenvalue
  push_cast
  ring

theorem ceil_cast (q : ℕ) : ((cuspidalCeilingSq q : ℕ) : ℝ) = 4 * q := by
  unfold cuspidalCeilingSq
  push_cast
  ring

theorem sqrt_ceil (q : ℕ) : √((cuspidalCeilingSq q : ℕ) : ℝ) = 2 * √(q : ℝ) := by
  rw [ceil_cast, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The unfolded eigenvalue at `q = p²` is the boost of a neighbour step at `p`.** `eisensteinEigenvalue (p²)` is the
trace of `p · boostU p` on the plane, it is the double copy of the photon at `p`, and its hole is the hole of the
boost. -/
theorem unfolded_is_boost {p : ℕ} (hp : 0 < p) :
    ((eisensteinEigenvalue (p ^ 2) : ℕ) : ℝ) = p * (boostMat (p : ℝ)).trace ∧
      ((eisensteinEigenvalue (p ^ 2) : ℕ) : ℝ) = RH.DoubleCopy.gravity p (p + 1) ∧
      ∀ r : ℝ, RH.HeckeHoles.kerrDelta (((eisensteinEigenvalue (p ^ 2) : ℕ) : ℝ) / 4) (√((p : ℝ) ^ 2) / 2) (p * r) =
        (p : ℝ) ^ 2 * RH.HeckeHoles.kerrDelta ((boostMat (p : ℝ)).trace / 4) (√1 / 2) r := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpp : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp'.ne'
  have h1 : ((eisensteinEigenvalue (p ^ 2) : ℕ) : ℝ) = p * (boostMat (p : ℝ)).trace := by
    rw [eis_cast, boostMat_trace]
    push_cast
    linear_combination -hpp
  refine ⟨h1, h1.trans (boost_double_copy hp').1, fun r => ?_⟩
  rw [eis_cast]
  push_cast
  exact boost_photon hp' r

/-- **The folded ceiling is the extremal edge.** `cuspidalCeilingSq q = (2√q)²`, and the hole at `λ = √(4q)` is
extremal, a double horizon at `√q/2`. -/
theorem ceiling_is_extremal (q : ℕ) :
    ((cuspidalCeilingSq q : ℕ) : ℝ) = (2 * √(q : ℝ)) ^ 2 ∧
      ∀ r : ℝ, RH.HeckeHoles.kerrDelta (√((cuspidalCeilingSq q : ℕ) : ℝ) / 4) (√(q : ℝ) / 2) r = (r - √(q : ℝ) / 2) ^ 2 := by
  refine ⟨by rw [← sqrt_ceil, Real.sq_sqrt (Nat.cast_nonneg _)], fun r => ?_⟩
  rw [sqrt_ceil]
  exact RH.HeckeHoles.edge_extremal q r

/-- **The folding cost, squared form**: `(q + 1)² − 4q = (q − 1)²`. -/
theorem folding_cost_sq (q : ℕ) :
    ((eisensteinEigenvalue q : ℕ) : ℤ) ^ 2 - ((cuspidalCeilingSq q : ℕ) : ℤ) = ((q : ℤ) - 1) ^ 2 := by
  unfold eisensteinEigenvalue cuspidalCeilingSq
  push_cast
  ring

/-- **The two folding costs and how they differ.** On eigenvalues the cost is `(q + 1) − 2√q = (√q − 1)²`; on squares
it is `(√q − 1)² (√q + 1)²`. The source's closing note writes `(q + 1)² − 4q = (√q − 1)²`; the factor `(√q + 1)²` is
missing there. -/
theorem folding_cost_two_forms (q : ℕ) :
    ((eisensteinEigenvalue q : ℕ) : ℝ) - √((cuspidalCeilingSq q : ℕ) : ℝ) = (√(q : ℝ) - 1) ^ 2 ∧
      ((eisensteinEigenvalue q : ℕ) : ℝ) ^ 2 - ((cuspidalCeilingSq q : ℕ) : ℝ) =
        (√(q : ℝ) - 1) ^ 2 * (√(q : ℝ) + 1) ^ 2 := by
  have h : √(q : ℝ) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  rw [sqrt_ceil, eis_cast, ceil_cast]
  refine ⟨by linear_combination -h, ?_⟩
  linear_combination (-(√(q : ℝ) ^ 2 + q) + 2) * h

/-- **At `q = p²` the folding cost is the gap of the neighbour step**: `(p − 1)²` on eigenvalues, which is
`(p² + 1)(1 − cos θ)` at the step's Wick angle, and `((p − 1)(p + 1))²` on squares. -/
theorem folding_cost_step {p : ℕ} (hp : 0 < p) :
    ((eisensteinEigenvalue (p ^ 2) : ℕ) : ℝ) - √((cuspidalCeilingSq (p ^ 2) : ℕ) : ℝ) = ((p : ℝ) - 1) ^ 2 ∧
      ((p : ℝ) - 1) ^ 2 = ((p : ℝ) ^ 2 + 1) * (1 - cos (WickAngle.wickAngle ((p : ℝ) ^ 2))) ∧
      ((eisensteinEigenvalue (p ^ 2) : ℕ) : ℤ) ^ 2 - ((cuspidalCeilingSq (p ^ 2) : ℕ) : ℤ) =
        (((p : ℤ) - 1) * ((p : ℤ) + 1)) ^ 2 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨?_, step_gap hp', ?_⟩
  · rw [(folding_cost_two_forms (p ^ 2)).1]
    push_cast
    rw [Real.sqrt_sq hp'.le]
  · rw [folding_cost_sq]
    push_cast
    ring

end FoldNumbers

/-! ## 8. The fold and unfold operators on a Brandt module -/

section Split

open YMClosure.FoldUnfoldOperator RH.EsTower

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Eisenstein line: multiples of the all-ones vector. -/
def eisLine (ι : Type) : Submodule ℝ (ι → ℝ) := Submodule.span ℝ {fun _ => 1}

/-- The pairing with the masses. -/
def massForm (m : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := m ⬝ᵥ v
  map_add' v w := by rw [dotProduct_add]
  map_smul' c v := by rw [dotProduct_smul, RingHom.id_apply]

/-- The cuspidal part: the vectors orthogonal to the all-ones vector for the masses. -/
def cuspPart (m : ι → ℝ) : Submodule ℝ (ι → ℝ) := LinearMap.ker (massForm m)

omit [DecidableEq ι] in
theorem mem_cuspPart {m v : ι → ℝ} : v ∈ cuspPart m ↔ m ⬝ᵥ v = 0 := LinearMap.mem_ker

omit [Fintype ι] [DecidableEq ι] in
theorem mem_eisLine {v : ι → ℝ} : v ∈ eisLine ι ↔ ∃ c : ℝ, c • (fun _ => (1 : ℝ)) = v := Submodule.mem_span_singleton

omit [DecidableEq ι] in
theorem mass_one (m : ι → ℝ) : m ⬝ᵥ (fun _ => (1 : ℝ)) = ∑ i, m i := by simp [dotProduct]

/-- **Unfold**: the projection onto the Eisenstein line, the mean of `v` for the masses. -/
noncomputable def unfoldP (m : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.toSpanSingleton ℝ (ι → ℝ) (fun _ => 1) ∘ₗ ((∑ i, m i)⁻¹ • massForm m)

/-- **Fold**: the projection onto the cuspidal part, `v` minus its mean. -/
noncomputable def foldP (m : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.id - unfoldP m

omit [DecidableEq ι] in
theorem unfoldP_apply (m v : ι → ℝ) : unfoldP m v = ((∑ i, m i)⁻¹ * (m ⬝ᵥ v)) • fun _ => 1 := rfl

omit [DecidableEq ι] in
theorem foldP_apply (m v : ι → ℝ) : foldP m v = v - unfoldP m v := rfl

omit [DecidableEq ι] in
theorem unfoldP_mem (m v : ι → ℝ) : unfoldP m v ∈ eisLine ι := mem_eisLine.2 ⟨_, rfl⟩

omit [DecidableEq ι] in
theorem foldP_mem {m : ι → ℝ} (hm : ∑ i, m i ≠ 0) (v : ι → ℝ) : foldP m v ∈ cuspPart m := by
  rw [mem_cuspPart, foldP_apply, unfoldP_apply, dotProduct_sub, dotProduct_smul, mass_one, smul_eq_mul]
  field_simp
  ring

/-- **The typed split of the thesis, filled**: for masses with nonzero sum, the Eisenstein line and the cuspidal part span
the module and meet only at zero. -/
def massSplit (m : ι → ℝ) (hm : ∑ i, m i ≠ 0) : EisensteinCuspidalSplit ℝ (ι → ℝ) where
  eisenstein := eisLine ι
  cuspidal := cuspPart m
  spans := by
    rw [eq_top_iff]
    intro v _
    have h : v = unfoldP m v + foldP m v := by rw [foldP_apply]; abel
    rw [h]
    exact Submodule.add_mem_sup (unfoldP_mem m v) (foldP_mem hm v)
  disjoint := by
    rw [eq_bot_iff]
    rintro v ⟨h1, h2⟩
    obtain ⟨c, rfl⟩ := mem_eisLine.1 h1
    have h3 := mem_cuspPart.1 h2
    rw [dotProduct_smul, mass_one, smul_eq_mul] at h3
    rw [(mul_eq_zero.1 h3).resolve_right hm, zero_smul]
    exact Submodule.zero_mem _

theorem mass_sum_ne {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (L : LevelData ι) : ∑ i, L.m i ≠ 0 :=
  (Finset.sum_pos (fun i _ => L.facts.m_pos i) Finset.univ_nonempty).ne'

/-- **The Brandt operator respects the split, at every level and prime of the tree's `LevelData`**: on the Eisenstein line
it is `eisensteinEigenvalue ℓ = ℓ + 1`, and it carries the cuspidal part into itself. -/
theorem brandt_split (L : LevelData ι) {ℓ : ℕ} (hℓ : ℓ ∈ L.primes) :
    (∀ v ∈ eisLine ι, L.B ℓ *ᵥ v = ((eisensteinEigenvalue ℓ : ℕ) : ℝ) • v) ∧
      ∀ v ∈ cuspPart L.m, L.B ℓ *ᵥ v ∈ cuspPart L.m := by
  constructor
  · intro v hv
    obtain ⟨c, rfl⟩ := mem_eisLine.1 hv
    rw [Matrix.mulVec_smul, smul_comm]
    congr 1
    funext i
    have h := L.facts.rowSum ℓ hℓ i
    rw [Pi.smul_apply, smul_eq_mul, mul_one, eis_cast, ← h]
    simp [Matrix.mulVec, dotProduct]
  · intro v hv
    rw [mem_cuspPart] at hv ⊢
    have h : L.m ⬝ᵥ (L.B ℓ *ᵥ v) = ((ℓ : ℝ) + 1) * (L.m ⬝ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← L.facts.rowSum ℓ hℓ j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, L.facts.selfAdj ℓ hℓ i j]
      ring
    rw [h, hv, mul_zero]

/-- **Fold and unfold commute with the Brandt operator, and add up to the identity.** -/
theorem fold_commutes [Nonempty ι] (L : LevelData ι) {ℓ : ℕ} (hℓ : ℓ ∈ L.primes) (v : ι → ℝ) :
    unfoldP L.m v + foldP L.m v = v ∧
      unfoldP L.m (L.B ℓ *ᵥ v) = L.B ℓ *ᵥ unfoldP L.m v ∧ foldP L.m (L.B ℓ *ᵥ v) = L.B ℓ *ᵥ foldP L.m v := by
  have hm := mass_sum_ne L
  obtain ⟨he, hc⟩ := brandt_split L hℓ
  have hsum : unfoldP L.m v + foldP L.m v = v := by rw [foldP_apply]; abel
  have hu0 : ∀ w ∈ cuspPart L.m, unfoldP L.m w = 0 := fun w hw => by
    rw [unfoldP_apply, mem_cuspPart.1 hw, mul_zero, zero_smul]
  have hu1 : ∀ w ∈ eisLine ι, unfoldP L.m w = w := fun w hw => by
    obtain ⟨c, rfl⟩ := mem_eisLine.1 hw
    rw [unfoldP_apply, dotProduct_smul, mass_one, smul_eq_mul]
    congr 1
    field_simp
  have h1 : unfoldP L.m (L.B ℓ *ᵥ v) = L.B ℓ *ᵥ unfoldP L.m v := by
    conv_lhs => rw [← hsum, Matrix.mulVec_add, map_add, hu0 _ (hc _ (foldP_mem hm v)), add_zero,
      he _ (unfoldP_mem L.m v), map_smul, hu1 _ (unfoldP_mem L.m v)]
    rw [he _ (unfoldP_mem L.m v)]
  refine ⟨hsum, h1, ?_⟩
  rw [foldP_apply, foldP_apply, h1, Matrix.mulVec_sub]

/-- **The cost of a fold.** A cuspidal eigenvalue within the ceiling lies below the Eisenstein one by at least
`(√ℓ − 1)²`. -/
theorem fold_cost_le {ℓ : ℕ} {lam : ℝ} (h : |lam| ≤ √((cuspidalCeilingSq ℓ : ℕ) : ℝ)) :
    (√(ℓ : ℝ) - 1) ^ 2 ≤ ((eisensteinEigenvalue ℓ : ℕ) : ℝ) - lam := by
  rw [← (folding_cost_two_forms ℓ).1]
  linarith [le_abs_self lam]

/-- **No map that commutes with the Brandt operator folds the photon into the cuspidal part**, where the ceiling holds: if
`F` commutes with `B_ℓ` and carries `v` of the Eisenstein line into the cuspidal part, then `F v = 0`. -/
theorem no_equivariant_fold (L : LevelData ι) {ℓ : ℕ} (hℓ : ℓ ∈ L.primes)
    (hR : ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → L.m ⬝ᵥ v = 0 → L.B ℓ *ᵥ v = lam • v →
      |lam| ≤ √((cuspidalCeilingSq ℓ : ℕ) : ℝ))
    (F : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hF : ∀ v, F (L.B ℓ *ᵥ v) = L.B ℓ *ᵥ F v) {v : ι → ℝ} (hv : v ∈ eisLine ι)
    (hFv : F v ∈ cuspPart L.m) : F v = 0 := by
  by_contra h0
  have h1 : L.B ℓ *ᵥ F v = ((eisensteinEigenvalue ℓ : ℕ) : ℝ) • F v := by
    rw [← hF, (brandt_split L hℓ).1 v hv, map_smul]
  have h2 := fold_cost_le (hR _ _ h0 (mem_cuspPart.1 hFv) h1)
  have hprime := (L.facts.primes_prime ℓ hℓ).1
  have h3 : (1 : ℝ) < √(ℓ : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (1 : ℝ) < ℓ := by exact_mod_cast hprime.one_lt
    linarith
  have h4 : 0 < (√(ℓ : ℝ) - 1) ^ 2 := pow_pos (by linarith) 2
  linarith

/-- The thesis's split at its own level, 167. -/
noncomputable def split167 : EisensteinCuspidalSplit ℝ (Fin 15 → ℝ) := massSplit L167data.m (mass_sum_ne L167data)

/-- The two operators at 167, in the thesis's types. -/
noncomputable def unfold167 : Unfold ℝ (Fin 15 → ℝ) split167 := unfoldP L167data.m
noncomputable def fold167 : Fold ℝ (Fin 15 → ℝ) split167 := foldP L167data.m

omit [Fintype ι] [DecidableEq ι] in
theorem eisLine_finrank [Nonempty ι] : Module.finrank ℝ (eisLine ι) = 1 :=
  finrank_span_singleton (by
    intro h
    have := congrFun h (Classical.arbitrary ι)
    simp at this)

omit [DecidableEq ι] in
theorem cuspPart_finrank {m : ι → ℝ} (hm : ∑ i, m i ≠ 0) : Module.finrank ℝ (cuspPart m) + 1 = Fintype.card ι := by
  have hs : Function.Surjective (massForm m) := fun c => ⟨(c * (∑ i, m i)⁻¹) • fun _ => 1, by
    show m ⬝ᵥ ((c * (∑ i, m i)⁻¹) • fun _ => (1 : ℝ)) = c
    rw [dotProduct_smul, mass_one, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hm, mul_one]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (massForm m)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  rw [cuspPart, add_comm]
  exact h

/-- **The thesis's dimensions at 167 are dimensions**: `eisensteinDim = 1` and `cuspidalDim167 = 14` are the ranks of the
two parts, `B₂` acts on the first by `eisensteinEigenvalue 2 = 3`, every eigenvalue on the second is within
`cuspidalCeilingSq 2 = 8` (`RH.EsTower.L167_ramanujan_abs_vendored`), and no map commuting with `B₂` folds the first into
the second. -/
theorem split167_facts :
    Module.finrank ℝ split167.eisenstein = eisensteinDim ∧ Module.finrank ℝ split167.cuspidal = cuspidalDim167 ∧
      (∀ v ∈ split167.eisenstein, L167data.B 2 *ᵥ v = ((eisensteinEigenvalue 2 : ℕ) : ℝ) • v) ∧
      (∀ v ∈ split167.cuspidal, ∀ lam : ℝ, v ≠ 0 → L167data.B 2 *ᵥ v = lam • v →
        |lam| ≤ √((cuspidalCeilingSq 2 : ℕ) : ℝ)) ∧
      ∀ F : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ), (∀ v, F (L167data.B 2 *ᵥ v) = L167data.B 2 *ᵥ F v) →
        ∀ v ∈ split167.eisenstein, F v ∈ split167.cuspidal → F v = 0 := by
  have h2 : 2 ∈ L167data.primes := Set.mem_singleton 2
  have hR : ∀ (v : Fin 15 → ℝ) (lam : ℝ), v ≠ 0 → L167data.m ⬝ᵥ v = 0 → L167data.B 2 *ᵥ v = lam • v →
      |lam| ≤ √((cuspidalCeilingSq 2 : ℕ) : ℝ) := fun v lam h0 hp he => by
    rw [sqrt_ceil]
    exact_mod_cast L167_ramanujan_abs_vendored v lam h0 hp he
  refine ⟨eisLine_finrank, ?_, (brandt_split L167data h2).1, fun v hv lam h0 he => hR v lam h0 (mem_cuspPart.1 hv) he,
    fun F hF v hv hFv => no_equivariant_fold L167data h2 hR F hF hv hFv⟩
  have h := cuspPart_finrank (mass_sum_ne L167data)
  rw [Fintype.card_fin] at h
  show Module.finrank ℝ (cuspPart L167data.m) = 14
  omega

end Split

/-! ## 9. The circle's radius and the cut-and-project -/

section Radius

open Real CartanMatrix RH.Connect.H4Fold YangMills.E8Block

/-- **The fold keeps every root of `E8`**: 240 roots go to 240 points of four-space. -/
theorem fold_keeps_roots :
    ((fun v => topQ goldenRatio (sreR v)) '' {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2}).ncard = 240 := by
  rw [fold_injOn.ncard_image]
  exact RH.E8Hodge.e8_roots_card_vendored.2

/-- **The golden step of the fold is the boost by `φ²`** on the plane of the two squared lengths `(perp, par)`, the hidden
one and the visible one: the same matrix `boostMat` as in a neighbour step, at `c = φ²`. -/
theorem fold_step_boost (v : Fin 8 → ℤ) :
    boostMat (goldenRatio ^ 2) *ᵥ ![Ico.perp (icoOf v), Ico.par (icoOf v)] =
      ![Ico.perp (icoOf (clock *ᵥ v)), Ico.par (icoOf (clock *ᵥ v))] := by
  have h : (goldenRatio ^ 2)⁻¹ = goldenConj ^ 2 := by rw [← inv_pow, inv_goldenRatio, neg_sq]
  rw [(clock_boost v).1, (clock_boost v).2.1, boostMat, h]
  generalize goldenConj ^ 2 = s
  generalize goldenRatio ^ 2 = t
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Its trace is 3. -/
theorem golden_boost_trace3 : (boostMat (goldenRatio ^ 2)).trace = 3 := by
  have h : (goldenRatio ^ 2)⁻¹ = goldenConj ^ 2 := by rw [← inv_pow, inv_goldenRatio, neg_sq]
  rw [boostMat_trace, h, goldenRatio_sq, goldenConj_sq]
  linarith [goldenRatio_add_goldenConj]

/-- **The trace on the lattice**: the `E8` form along the golden step obeys the recursion of the boost,
`Q(C v) + Q(C⁻¹ v) = tr (boost by φ²) · Q(v)`. -/
theorem fold_step_recursion (v : Fin 8 → ℤ) :
    ((RH.DLadder.Qi (clock *ᵥ v) + RH.DLadder.Qi (clockInv *ᵥ v) : ℤ) : ℝ) =
      (boostMat (goldenRatio ^ 2)).trace * (RH.DLadder.Qi v : ℝ) := by
  rw [golden_boost_trace3, qi_clock_three_term]
  push_cast
  ring

/-- **No neighbour step has the golden boost**: `c + 1/c = 3` has no rational solution. -/
theorem no_rational_golden_boost (c : ℚ) (hc : c ≠ 0) : (boostMat (c : ℝ)).trace ≠ (boostMat (goldenRatio ^ 2)).trace := by
  rw [golden_boost_trace3, boostMat_trace]
  intro h
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have h1 : (2 * (c : ℝ) - 3) ^ 2 = 5 := by
    have h2 : (c : ℝ) * (c : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hc'
    linear_combination 4 * (c : ℝ) * h - 4 * h2
  have h5 : Irrational (√5) := by simpa using Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  apply h5
  refine ⟨|2 * c - 3|, ?_⟩
  rw [← h1, Real.sqrt_sq_eq_abs]
  push_cast
  rfl

/-- **The circle's radius and the cut-and-project, side by side.** The step at a prime `p`: the plane `U` is added to
`E8`, and `boostU p` divides one null direction by `p` and multiplies the other. The fold: no plane is added, the golden
step is an automorphism `C` of `ℤ⁸`, and the boost by `φ²` acts on the hidden and visible lengths of `E8` itself. The two
are one kind of matrix and never the same one: no rational boost has the trace of the golden one. -/
theorem radius_and_fold (p : ℕ) (hp : p.Prime) :
    ((plusU (e8Kneser p hp).L').map
          (nbrIso (halfDot 8) p (e8Kneser p hp).v (e8Kneser p hp).y).toAddMonoidHom = plusU e8 ∧
        ∀ (x : Fin 8 → ℚ) (a b : ℚ), boostU (p : ℚ) (x, a, b) = (x, a / p, p * b)) ∧
      (clock * clockInv = 1 ∧ clockInv * clock = 1 ∧
        ∀ v : Fin 8 → ℤ, boostMat (goldenRatio ^ 2) *ᵥ ![Ico.perp (icoOf v), Ico.par (icoOf v)] =
          ![Ico.perp (icoOf (clock *ᵥ v)), Ico.par (icoOf (clock *ᵥ v))]) ∧
      (boostMat (p : ℝ)).trace ≠ (boostMat (goldenRatio ^ 2)).trace := by
  refine ⟨⟨(e8_plane p hp).1, fun x a b => boostU_apply _ _ _ _⟩, ⟨clock_spec.1, clock_spec.2.1, fold_step_boost⟩, ?_⟩
  have h := no_rational_golden_boost (p : ℚ) (by exact_mod_cast hp.ne_zero)
  simpa using h

end Radius

end RH.PlaneJoins

#print axioms RH.PlaneJoins.mem_signedWords
#print axioms RH.PlaneJoins.card_signedWords
#print axioms RH.PlaneJoins.card_signedWords_four
#print axioms RH.PlaneJoins.card_intShell
#print axioms RH.PlaneJoins.roots_constrA_ncard
#print axioms RH.PlaneJoins.sumFour_min
#print axioms RH.PlaneJoins.sumFour_shell_ncard
#print axioms RH.PlaneJoins.shell_toQ_ncard
#print axioms RH.PlaneJoins.roots_rank16_480
#print axioms RH.PlaneJoins.affGen_four
#print axioms RH.PlaneJoins.bw16_eq_lam
#print axioms RH.PlaneJoins.bw16_min_ncard
#print axioms RH.PlaneJoins.bw16_min
#print axioms RH.PlaneJoins.bw16_le
#print axioms RH.PlaneJoins.e8_roots_ncard
#print axioms RH.PlaneJoins.laminated_ladder_counts
#print axioms RH.PlaneJoins.ladder_kissing
#print axioms RH.PlaneJoins.built_numerals_are_counts
#print axioms RH.PlaneJoins.leechQ_min_ncard
#print axioms RH.PlaneJoins.three_rungs_roots
#print axioms RH.PlaneJoins.rank16_rung
#print axioms RH.PlaneJoins.bw32_count
#print axioms RH.PlaneJoins.three_rungs_plus_plane
#print axioms RH.PlaneJoins.rootless_rootful_map
#print axioms RH.PlaneJoins.unfolded_is_boost
#print axioms RH.PlaneJoins.ceiling_is_extremal
#print axioms RH.PlaneJoins.folding_cost_sq
#print axioms RH.PlaneJoins.folding_cost_two_forms
#print axioms RH.PlaneJoins.folding_cost_step
#print axioms RH.PlaneJoins.massSplit
#print axioms RH.PlaneJoins.brandt_split
#print axioms RH.PlaneJoins.fold_commutes
#print axioms RH.PlaneJoins.fold_cost_le
#print axioms RH.PlaneJoins.no_equivariant_fold
#print axioms RH.PlaneJoins.split167_facts
#print axioms RH.PlaneJoins.fold_keeps_roots
#print axioms RH.PlaneJoins.fold_step_boost
#print axioms RH.PlaneJoins.golden_boost_trace3
#print axioms RH.PlaneJoins.fold_step_recursion
#print axioms RH.PlaneJoins.no_rational_golden_boost
#print axioms RH.PlaneJoins.radius_and_fold
