import Vendor.Whole.Dec20.SlotCycle.SlotCycle
import Vendor.Whole.Dec24.LeechIsometry.Shells
import Vendor.Whole.Dec25.ShellTwoAdic.Tower
import Vendor.Whole.Dec25.RungPrice.RungPrice
import Vendor.Nov08.Lvl3StabilityBand
import Vendor.Whole.Dec27.DoublingLadder.Ladder
import Vendor.Whole.Dec24.PlaneJoins.CascadeCounts
import Vendor.Whole.Dec29.AmplituhedronParity.Leaders
import Vendor.Whole.Dec29.AmplituhedronParity.Consecutive
import Vendor.Whole.Dec29.PositroidBoundary.Spec
import Vendor.Whole.Dec25.AmplituhedronABL.BoundedAffinePerm
import Vendor.Whole.Dec30.KissingSlope.Leech
import Vendor.Whole.Dec30.KissingSlope.E8Slope
import Vendor.Whole.Dec30.HermiteJoin.E8Unique
import Vendor.Whole.Dec30.HermiteJoin.Hermite

/-!
# Lattices, codes and positive geometry: eight folders joined by their theorems

Each section below uses a proved theorem of one folder together with a proved theorem of another body of work, so that
the statement graph counts the folder as joined.

* **The slot cycle of three `E8`s is a signed permutation of Conway's coordinates** (`SlotCycle`, `LeechIsometry`).
  Turyn's cycle `(u, v, w) ↦ (v, w, u)` of the three `E8` blocks (`RH.Turyn.cyc3`), carried to `√8 Λ` by the explicit
  isometry `RH.LeechIsometry.turynMap`, is `x ↦ (εᵢ x_{σ i})ᵢ` with signs `εᵢ = ±1` and a coordinate permutation `σ` of
  order 3 with no fixed point (cycle type `3⁸`) (`turynMap_cyc3`, `slot_cycle_leechInt`). So it is a monomial
  automorphism of `√8 Λ`. That every monomial automorphism of `√8 Λ` lies in `2¹²:M24`, and that a permutation of
  cycle type `3⁸` in `M24` is of class `3B`, is classical and is **not proved here**.
* **Kolberg's 2-adic tower in three `E8`s glued** (`ShellTwoAdic`, `LeechIsometry`). The shell of norm `2n` of the
  Turyn lattice `leechT`, `n` odd, is `759 · 2⁷ · C(n)` modulo `2¹⁵`, `C(n)` the number of vectors of `ℤ²⁴` odd on
  exactly one octad (`turyn_shell_octad`), and it is divisible by `2¹²`, `2¹³`, `2¹⁴`, `2¹⁵` on the four odd classes
  (`turyn_shell_tower`). Both are transports through the isometry (`leechT_shell_golay`); the statements about
  `leechT` are new.
* **The rung price bounds the band's far floor** (`RungPrice`, the thesis band reduction `StabilityBand`). The far
  floor `k(T) − 2 Σ_{2 ≤ m ≤ n} Λ(m)/√m` of the band reduction is at most `k(T) − k(0) − 2 log 2 · √n`
  (`farFloor_le_rungPrice`). The bound uses only Chebyshev's estimate (`RH.RungPrice.sqrt_le_price`), not RH.
* **`BW₁₆` is a slice of Leech** (`DoublingLadder`, `Turyn`, `SlotCycle`, `LeechIsometry`, `PlaneJoins`). The Leech
  vectors of the Turyn lattice whose third `E8` block vanishes are exactly the Hadamard flips of `BW₁₆`, the doubling
  ladder's fourth rung (`bw16_eq_turyn_slice`), with the form doubled (`turyn_slice_dot`), and `4320` of them are
  minimal (`turyn_slice_min_ncard`, from `RH.PlaneJoins.bw16_min_ncard` through the bijection).
* **(11.2) as a code statement** (`AmplituhedronParity`, `AmplituhedronCodes`). The flip word of the consecutive
  sequence, and of the dual twistors, has Hamming weight exactly `k`, the weight of the first sequence's word
  (`consecutive_word_weight`, `two_words_same_weight`, `dual_twistor_word`); at 27 particles it is a Golay coset leader
  (`consecutive_golay_leader`).
* **Henry's bounded affine permutations are the paper's decorated permutations** (`PositroidBoundary`,
  `AmplituhedronABL`). The window of every `AmplituhedronABL.BAP k n` lies in `RH.PositroidBoundary.cells k n`
  (`bapWindow_mem_cells`), it determines the permutation (`bap_f_eq_of_window`), and so Henry's structure has at most
  the 33 cells of `Gr≥0(2, 4)` (`bap_two_four_ncard`).
* **The kissing number of every extremal lattice from one slope** (`KissingSlope`, `HermiteJoin`). A lattice of
  covolume 1 in `ℝ⁸` with every nonzero vector of length at least `√2` has exactly 240 vectors of length `√2`
  (`kissing_eight_of_extremal`); in `ℝ²⁴` with minimum 2 it has 196560 of length 2 (`kissing_twentyfour_of_extremal`).
  The counts come from the kissing law and the slope of the Cohn–Elkies function, with no classification of the lattice;
  with HermiteJoin's characterisations, every lattice isometric to `E8` or Leech gets its count the same way
  (`kissing_eight_of_isometric`, `kissing_twentyfour_of_isometric`).

`LeechDesigns` is not joined here: `RH.WaysJoins.leech_round` already uses `RH.LeechDesigns.minQ_isDesign`.
-/

set_option autoImplicit false

noncomputable section

open Matrix

namespace RH.TreeStitch.LinksCodes

-- A port in the import cone makes `Classical.decEq` and `Classical.propDecidable` global instances; the `decide`s and
-- the matrices here use the standard instances.
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The slot cycle as a signed permutation of Conway's coordinates -/

section SlotCycle

/-- The coordinate map of the slot cycle: position `i` of block `j` goes to position `i` of block `j + 1`. -/
def cycP : Equiv.Perm (Fin 24) :=
  ((RH.CodeLadder.blockEquiv 8 3).symm.trans ((Equiv.refl (Fin 8)).prodCongr (finRotate 3))).trans
    (RH.CodeLadder.blockEquiv 8 3)

theorem cycP_blockEquiv (i : Fin 8) (j : Fin 3) :
    cycP (RH.CodeLadder.blockEquiv 8 3 (i, j)) = RH.CodeLadder.blockEquiv 8 3 (i, finRotate 3 j) := by
  simp [cycP]

/-- The slot cycle reads each coordinate one block further on. -/
theorem cyc3_apply (y : Fin 24 → ℤ) (t : Fin 24) : RH.Turyn.cyc3 (n := 8) y t = y (cycP t) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (RH.CodeLadder.blockEquiv 8 3).surjective t
  rw [cycP_blockEquiv]
  show RH.Turyn.glue3 (RH.CodeLadder.blk (k := 3) (n := 8) 1 y) (RH.CodeLadder.blk (k := 3) (n := 8) 2 y)
    (RH.CodeLadder.blk (k := 3) (n := 8) 0 y) (RH.CodeLadder.blockEquiv 8 3 (i, j)) = _
  rw [RH.Turyn.glue3_apply]
  fin_cases j
  · show RH.CodeLadder.blk (k := 3) (n := 8) 1 y i = y (RH.CodeLadder.blockEquiv 8 3 (i, finRotate 3 0))
    rw [show finRotate 3 0 = 1 by decide]
    rfl
  · show RH.CodeLadder.blk (k := 3) (n := 8) 2 y i = y (RH.CodeLadder.blockEquiv 8 3 (i, finRotate 3 1))
    rw [show finRotate 3 1 = 2 by decide]
    rfl
  · show RH.CodeLadder.blk (k := 3) (n := 8) 0 y i = y (RH.CodeLadder.blockEquiv 8 3 (i, finRotate 3 2))
    rw [show finRotate 3 2 = 0 by decide]
    rfl

theorem finRotate3_cube : ∀ j : Fin 3, finRotate 3 (finRotate 3 (finRotate 3 j)) = j := by decide

theorem finRotate3_ne : ∀ j : Fin 3, finRotate 3 j ≠ j := by decide

theorem cycP_cube (t : Fin 24) : cycP (cycP (cycP t)) = t := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (RH.CodeLadder.blockEquiv 8 3).surjective t
  rw [cycP_blockEquiv, cycP_blockEquiv, cycP_blockEquiv, finRotate3_cube]

theorem cycP_ne (t : Fin 24) : cycP t ≠ t := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (RH.CodeLadder.blockEquiv 8 3).surjective t
  rw [cycP_blockEquiv]
  intro h
  exact finRotate3_ne j (congrArg Prod.snd ((RH.CodeLadder.blockEquiv 8 3).injective h))

theorem permT_permT (x : Fin 24) : RH.LeechIsometry.permT (RH.LeechIsometry.permT x) = x :=
  RH.LeechIsometry.permT.right_inv x

/-- The coordinate permutation of the slot cycle in Conway's coordinates: `σ = permT ∘ cycP ∘ permT`. -/
def slotPerm : Equiv.Perm (Fin 24) := RH.LeechIsometry.permT.trans (cycP.trans RH.LeechIsometry.permT)

theorem slotPerm_apply (i : Fin 24) :
    slotPerm i = RH.LeechIsometry.permT (cycP (RH.LeechIsometry.permT i)) := rfl

/-- The signs of the slot cycle in Conway's coordinates. -/
def slotSign (i : Fin 24) : ℤ := RH.LeechIsometry.signT i * RH.LeechIsometry.signT (slotPerm i)

/-- `had` on each block commutes with moving the blocks round. -/
theorem had24_cyc3 (u : Fin 24 → ℤ) :
    RH.LeechIsometry.had24 *ᵥ RH.Turyn.cyc3 (n := 8) u = RH.Turyn.cyc3 (n := 8) (RH.LeechIsometry.had24 *ᵥ u) := by
  have hu : RH.Turyn.glue3 (RH.CodeLadder.blk (k := 3) (n := 8) 0 u) (RH.CodeLadder.blk (k := 3) (n := 8) 1 u)
      (RH.CodeLadder.blk (k := 3) (n := 8) 2 u) = u := RH.Turyn.glue3_blk (n := 8) u
  calc RH.LeechIsometry.had24 *ᵥ RH.Turyn.cyc3 (n := 8) u
      = RH.LeechIsometry.had24 *ᵥ RH.Turyn.glue3 (RH.CodeLadder.blk (k := 3) (n := 8) 1 u)
          (RH.CodeLadder.blk (k := 3) (n := 8) 2 u) (RH.CodeLadder.blk (k := 3) (n := 8) 0 u) := rfl
    _ = RH.Turyn.glue3 (RH.Turyn.had *ᵥ RH.CodeLadder.blk (k := 3) (n := 8) 1 u)
          (RH.Turyn.had *ᵥ RH.CodeLadder.blk (k := 3) (n := 8) 2 u)
          (RH.Turyn.had *ᵥ RH.CodeLadder.blk (k := 3) (n := 8) 0 u) := RH.LeechIsometry.had24_glue3 _ _ _
    _ = RH.Turyn.cyc3 (RH.Turyn.glue3 (RH.Turyn.had *ᵥ RH.CodeLadder.blk (k := 3) (n := 8) 0 u)
          (RH.Turyn.had *ᵥ RH.CodeLadder.blk (k := 3) (n := 8) 1 u)
          (RH.Turyn.had *ᵥ RH.CodeLadder.blk (k := 3) (n := 8) 2 u)) := (RH.Turyn.cyc3_glue3 _ _ _).symm
    _ = RH.Turyn.cyc3 (n := 8) (RH.LeechIsometry.had24 *ᵥ u) := by
          rw [← RH.LeechIsometry.had24_glue3, hu]

/-- **The slot cycle in Conway's coordinates.** Through Turyn's isometry `turynMap` onto `√8 Λ`, the cycle
`(u, v, w) ↦ (v, w, u)` of the three `E8` blocks is the signed permutation `x ↦ (εᵢ x_{σ i})ᵢ`. -/
theorem turynMap_cyc3 (u : Fin 24 → ℤ) :
    RH.LeechIsometry.turynMap (RH.Turyn.cyc3 (n := 8) u) =
      fun i => slotSign i * RH.LeechIsometry.turynMap u (slotPerm i) := by
  funext i
  have hP : RH.LeechIsometry.permT (slotPerm i) = cycP (RH.LeechIsometry.permT i) :=
    permT_permT (cycP (RH.LeechIsometry.permT i))
  show RH.LeechIsometry.signT i * (RH.LeechIsometry.had24 *ᵥ RH.Turyn.cyc3 (n := 8) u) (RH.LeechIsometry.permT i) =
    slotSign i * (RH.LeechIsometry.signT (slotPerm i) *
      (RH.LeechIsometry.had24 *ᵥ u) (RH.LeechIsometry.permT (slotPerm i)))
  rw [had24_cyc3, cyc3_apply, hP]
  unfold slotSign
  linear_combination (-(RH.LeechIsometry.signT i) * (RH.LeechIsometry.had24 *ᵥ u) (cycP (RH.LeechIsometry.permT i))) *
    RH.LeechIsometry.signT_sq (slotPerm i)

/-- **The slot cycle is a monomial automorphism of `√8 Λ`**: the signed permutation `x ↦ (εᵢ x_{σ i})ᵢ` maps `√8 Λ`
into itself and keeps its dot product; the signs are `±1`; `σ` has order 3 and no fixed point (cycle type `3⁸`).
Membership is from the slot cycle on Turyn's lattice (`RH.Turyn.cyc3_mem_leechT`) through the isometry
(`RH.LeechIsometry.turyn_onto`); the dot product from `RH.Turyn.dot_cyc3` and `RH.LeechIsometry.turyn_isometry`.
That such an automorphism lies in `2¹²:M24`, of `M24`-class `3B`, is classical and not proved here. -/
theorem slot_cycle_leechInt :
    (∀ x ∈ RH.LeechLattice.leechInt, (fun i => slotSign i * x (slotPerm i)) ∈ RH.LeechLattice.leechInt) ∧
    (∀ x ∈ RH.LeechLattice.leechInt, ∀ y ∈ RH.LeechLattice.leechInt,
      (fun i => slotSign i * x (slotPerm i)) ⬝ᵥ (fun i => slotSign i * y (slotPerm i)) = x ⬝ᵥ y) ∧
    (∀ i, slotSign i * slotSign i = 1) ∧ (∀ i, slotPerm (slotPerm (slotPerm i)) = i) ∧ (∀ i, slotPerm i ≠ i) := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := RH.LeechIsometry.turyn_onto.2 x hx
    rw [← turynMap_cyc3 u]
    exact (RH.LeechIsometry.turyn_onto.1 _).2 (RH.Turyn.cyc3_mem_leechT hu)
  · obtain ⟨u, -, rfl⟩ := RH.LeechIsometry.turyn_onto.2 x hx
    obtain ⟨v, -, rfl⟩ := RH.LeechIsometry.turyn_onto.2 y hy
    rw [← turynMap_cyc3 u, ← turynMap_cyc3 v, RH.LeechIsometry.turyn_isometry.2.2.2,
      RH.LeechIsometry.turyn_isometry.2.2.2]
    exact congrArg (fun t => 2 * t) (RH.Turyn.dot_cyc3 (n := 8) u v)
  · unfold slotSign
    have h1 := RH.LeechIsometry.signT_sq i
    have h2 := RH.LeechIsometry.signT_sq (slotPerm i)
    linear_combination (RH.LeechIsometry.signT (slotPerm i) * RH.LeechIsometry.signT (slotPerm i)) * h1 + h2
  · simp only [slotPerm_apply, permT_permT, cycP_cube]
  · intro h
    apply cycP_ne (RH.LeechIsometry.permT i)
    have h' := congrArg RH.LeechIsometry.permT h
    rwa [slotPerm_apply, permT_permT] at h'

end SlotCycle

/-! ## 2. Kolberg's 2-adic tower in three `E8`s glued -/

section ShellTwoAdic

/-- **The Turyn shells modulo `2¹⁵`.** For odd `n`, the number of vectors of the lattice of three `E8`s glued by the
Turyn twist with `¼ u · u = 2n` is `759 · 2⁷ · C(n)` modulo `2¹⁵`, `C(n)` the number of vectors of `ℤ²⁴` of norm `4n`
odd on exactly one octad. A transport through the isometry (`RH.LeechIsometry.leechT_shell_golay`) of
`RH.ShellTwoAdic.golayShell_octad`. -/
theorem turyn_shell_octad {n : ℕ} (hn : n % 2 = 1) :
    (32768 : ℤ) ∣ ({u : Fin 24 → ℤ | u ∈ RH.Turyn.leechT ∧ u ⬝ᵥ u = 8 * (n : ℤ)}.ncard : ℤ) -
      759 * 128 * RH.ShellTwoAdic.octad n := by
  rw [RH.LeechIsometry.leechT_shell_golay]
  exact RH.ShellTwoAdic.golayShell_octad hn

/-- **Kolberg's tower on the Turyn shells.** For odd `n`, the shell `¼ u · u = 2n` of three `E8`s glued is divisible by
`2¹²`; by `2¹³` when `n ≡ 1, 5, 7 (mod 8)`, by `2¹⁴` when `n ≡ 1 (mod 4)`, by `2¹⁵` when `n ≡ 1 (mod 8)`. A transport
through the isometry (`RH.LeechIsometry.leechT_shell_golay`) of `RH.ShellTwoAdic.golayShell_dvd`. -/
theorem turyn_shell_tower {n : ℕ} (hn : n % 2 = 1) :
    (4096 : ℤ) ∣ ({u : Fin 24 → ℤ | u ∈ RH.Turyn.leechT ∧ u ⬝ᵥ u = 8 * (n : ℤ)}.ncard : ℤ) ∧
      ((n % 8 = 1 ∨ n % 8 = 5 ∨ n % 8 = 7) →
        (8192 : ℤ) ∣ ({u : Fin 24 → ℤ | u ∈ RH.Turyn.leechT ∧ u ⬝ᵥ u = 8 * (n : ℤ)}.ncard : ℤ)) ∧
      (n % 4 = 1 → (16384 : ℤ) ∣ ({u : Fin 24 → ℤ | u ∈ RH.Turyn.leechT ∧ u ⬝ᵥ u = 8 * (n : ℤ)}.ncard : ℤ)) ∧
      (n % 8 = 1 → (32768 : ℤ) ∣ ({u : Fin 24 → ℤ | u ∈ RH.Turyn.leechT ∧ u ⬝ᵥ u = 8 * (n : ℤ)}.ncard : ℤ)) := by
  rw [RH.LeechIsometry.leechT_shell_golay]
  exact RH.ShellTwoAdic.golayShell_dvd hn

end ShellTwoAdic

/-! ## 3. The rung price bounds the band's far floor -/

section RungPrice

/-- The band reduction's prime mass `Σ_{2 ≤ m ≤ n} Λ(m) m^{−½}` is the thesis' `Σ_{1 ≤ m ≤ n} Λ(m)/√m`. -/
theorem stabilityCombMass_eq (n : ℕ) :
    RiemannHypothesis.StabilityBand.combMass n = RH.Thesis.LevyEnergy.combMass n := by
  unfold RiemannHypothesis.StabilityBand.combMass RH.Thesis.LevyEnergy.combMass
  rw [Nat.floor_natCast]
  have hsub : ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m / Real.sqrt m =
      ∑ m ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt m / Real.sqrt m := by
    refine Finset.sum_subset (fun m hm => ?_) (fun m hm hm' => ?_)
    · rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc] at hm'
      have h0 : m = 0 := by omega
      subst h0
      simp
  rw [hsub]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h2
  · rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg (Nat.cast_nonneg m), ← Real.sqrt_eq_rpow,
      div_eq_mul_inv]
  · interval_cases m <;> simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- **The rung price bounds the band's far floor.** The far floor `k(T) − 2 Σ_{2 ≤ m ≤ n} Λ(m)/√m` of the thesis band
reduction (`RiemannHypothesis.StabilityBand.farFloor`, the lower bound of the collapsed multiplier used by
`collapsedMultiplier_ge_farFloor` and by `RH.LevelFour.Band.farFloor_ge` at `n = 4`, `T = 130`) is at most
`k(T) − k(0) − 2 log 2 · √n`, from the rung price `2 log 2 · √n ≤ −rungMass n` (`RH.RungPrice.sqrt_le_price`, Chebyshev's
bound on `ψ`, no RH) and `farMass ≥ 0`. So the band can close level `n` only with a window `T` where
`k(T) − k(0) > 2 log 2 · √n`. That `k(T)` grows like `log T` (so `T` must grow like `e^{c√n}`) is classical and not
proved here. -/
theorem farFloor_le_rungPrice {n : ℕ} (hn : 2 ≤ n) (T : ℝ) :
    RiemannHypothesis.StabilityBand.farFloor n T ≤
      RH.Thesis.archKernel T - RH.Thesis.archKernel 0 - 2 * Real.log 2 * Real.sqrt n := by
  have h1 := RH.RungPrice.sqrt_le_price hn
  have h2 := RH.RungPrice.farMass_nonneg (Real.log ((n : ℝ) + 1))
  have h3 : RiemannHypothesis.StabilityBand.farFloor n T =
      RH.Thesis.archKernel T - 2 * RH.Thesis.LevyEnergy.combMass n := by
    rw [← stabilityCombMass_eq]
    rfl
  unfold RH.ZQSwitch.MagicMap.rungMass at h1
  rw [h3]
  linarith

end RungPrice

/-! ## 4. `BW₁₆` is a slice of the Leech lattice -/

section Slice

/-- The flip on the binary digit 0 at length 8 is Turyn's Hadamard doubling `had`. -/
theorem flipJ_zero_eq_had (v : Fin 8 → ℤ) : RH.DoublingLadder.flipJ (m := 3) 0 v = RH.Turyn.had *ᵥ v := by
  have hnb : ∀ x : Fin 8, RH.DoublingLadder.nb (m := 3) 0 x = ![1, 0, 3, 2, 5, 4, 7, 6] x := by
    intro x
    apply (RH.CodeDescent.ptEquiv 3).injective
    rw [RH.DoublingLadder.pt_nb, RH.CodeDescent.ptEquiv_apply, RH.CodeDescent.ptEquiv_apply]
    revert x
    decide
  have hpt : ∀ x : Fin 8, RH.CodeDescent.ptEquiv 3 x 0 = ![0, 1, 0, 1, 0, 1, 0, 1] x := by
    intro x
    rw [RH.CodeDescent.ptEquiv_apply]
    revert x
    decide
  have s0 : RH.BW32Clifford.sgnZ 0 = 1 := rfl
  have s1 : RH.BW32Clifford.sgnZ 1 = -1 := rfl
  funext x
  rw [RH.DoublingLadder.flipJ_apply, hnb, hpt]
  fin_cases x <;> simp [s0, s1, RH.Turyn.had, Matrix.mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

/-- `had` twice is twice. -/
theorem had_had (z : Fin 8 → ℤ) : RH.Turyn.had *ᵥ (RH.Turyn.had *ᵥ z) = (2 : ℤ) • z := by
  rw [Matrix.mulVec_mulVec, RH.LeechIsometry.had_sq, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem had_injective : Function.Injective (fun z : Fin 8 → ℤ => RH.Turyn.had *ᵥ z) := by
  intro a b h
  apply smul_right_injective (Fin 8 → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0)
  show (2 : ℤ) • a = (2 : ℤ) • b
  rw [← had_had, ← had_had]
  exact congrArg (fun z => RH.Turyn.had *ᵥ z) h

/-- `had` doubles the dot product. -/
theorem had_dot (u u' : Fin 8 → ℤ) : (RH.Turyn.had *ᵥ u) ⬝ᵥ (RH.Turyn.had *ᵥ u') = 2 * (u ⬝ᵥ u') := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, RH.LeechIsometry.had_sym, Matrix.mulVec_mulVec,
    RH.LeechIsometry.had_sq, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]

/-- The slice map: a vector of length 16, cut into its halves, flipped by `had` on each, put in the first two `E8`
blocks of Turyn's coordinates with the third block zero. -/
def sliceMap (v : Fin 16 → ℤ) : Fin 24 → ℤ :=
  RH.Turyn.glue3 (RH.Turyn.had *ᵥ RH.DoublingLadder.lo (m := 3) v) (RH.Turyn.had *ᵥ RH.DoublingLadder.hi (m := 3) v) 0

/-- **`BW₁₆` is the slice of Leech over one `E8` set to zero.** A vector `v` of length 16 lies in the tree's `BW₁₆`
(`RH.PlaneJoins.bw16`, the double of `E8` on the doubling ladder, `RH.DoublingLadder.dbl_lam_three`) exactly when its
slice image lies in the Turyn lattice of three `E8`s glued. The ladder's condition "`lo v − hi v ∈ J E8`" is Turyn's
"`x ∈ A ∩ B = 2E8`" (`RH.Turyn.latA_inf_latB`, `RH.Turyn.two_mem_latB`). -/
theorem bw16_eq_turyn_slice (v : Fin 16 → ℤ) : v ∈ RH.PlaneJoins.bw16 ↔ sliceMap v ∈ RH.Turyn.leechT := by
  rw [show RH.PlaneJoins.bw16 = RH.DoublingLadder.dbl (m := 3) 0 (RH.CodeDescent.lam 3) from
    (RH.DoublingLadder.dbl_lam_three 0).symm, RH.DoublingLadder.mem_dbl, RH.CodeDescent.lam_three]
  unfold sliceMap
  generalize hp : RH.Turyn.had *ᵥ RH.DoublingLadder.lo (m := 3) v = p
  generalize hq : RH.Turyn.had *ᵥ RH.DoublingLadder.hi (m := 3) v = q
  constructor
  · rintro ⟨hlo, hhi, z, hz, hzv⟩
    rw [flipJ_zero_eq_had] at hzv
    have hpA : p ∈ RH.Turyn.latA := RH.Turyn.latA_eq_had.2 ⟨_, hlo, hp.symm⟩
    have hqA : q ∈ RH.Turyn.latA := RH.Turyn.latA_eq_had.2 ⟨_, hhi, hq.symm⟩
    have hx : p + q ∈ RH.Turyn.latB := by
      have e : p + q = (2 : ℤ) • (z + q) := by
        calc p + q = RH.Turyn.had *ᵥ (RH.DoublingLadder.lo (m := 3) v + RH.DoublingLadder.hi (m := 3) v) := by
              rw [Matrix.mulVec_add, hp, hq]
          _ = RH.Turyn.had *ᵥ (RH.Turyn.had *ᵥ z + (2 : ℤ) • RH.DoublingLadder.hi (m := 3) v) := by
              rw [hzv, two_smul]
              congr 1
              abel
          _ = (2 : ℤ) • (z + q) := by
              rw [Matrix.mulVec_add, had_had, Matrix.mulVec_smul, hq, smul_add]
      rw [e]
      exact RH.Turyn.two_mem_latB (add_mem hz (RH.Turyn.latA_le hqA))
    refine ⟨-q, neg_mem hqA, -p, neg_mem hpA, p + q, hx, ?_⟩
    congr 1 <;> abel
  · rintro ⟨a, ha, b, hb, x, hx, h⟩
    have h0 := congrArg (RH.CodeLadder.blk (k := 3) (n := 8) 0) h
    have h1 := congrArg (RH.CodeLadder.blk (k := 3) (n := 8) 1) h
    have h2 := congrArg (RH.CodeLadder.blk (k := 3) (n := 8) 2) h
    simp only [RH.Turyn.blk_glue3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hxA : x ∈ RH.Turyn.latA := by
      have e : x = (a + b + x) - a - b := by abel
      rw [e, ← h2]
      exact sub_mem (sub_mem (zero_mem _) ha) hb
    have hpA : p ∈ RH.Turyn.latA := by rw [h0]; exact add_mem ha hxA
    have hqA : q ∈ RH.Turyn.latA := by rw [h1]; exact add_mem hb hxA
    obtain ⟨z₀, hz₀, hpz⟩ := RH.Turyn.latA_eq_had.1 hpA
    obtain ⟨z₁, hz₁, hqz⟩ := RH.Turyn.latA_eq_had.1 hqA
    have hlo : RH.DoublingLadder.lo (m := 3) v = z₀ := had_injective (hp.trans hpz)
    have hhi : RH.DoublingLadder.hi (m := 3) v = z₁ := had_injective (hq.trans hqz)
    obtain ⟨e, he, hxe⟩ := RH.Turyn.latA_inf_latB hxA hx
    have hpq : p + q = x := by
      rw [h0, h1]
      calc a + x + (b + x) = (a + b + x) + x := by abel
        _ = x := by rw [← h2, zero_add]
    have hhe : RH.Turyn.had *ᵥ e = z₀ + z₁ := by
      apply smul_right_injective (Fin 8 → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0)
      show (2 : ℤ) • (RH.Turyn.had *ᵥ e) = (2 : ℤ) • (z₀ + z₁)
      rw [← Matrix.mulVec_smul, ← hxe, ← hpq, hpz, hqz, ← Matrix.mulVec_add, had_had]
    refine ⟨by rw [hlo]; exact hz₀, by rw [hhi]; exact hz₁, e - q, sub_mem he (RH.Turyn.latA_le hqA), ?_⟩
    rw [flipJ_zero_eq_had, Matrix.mulVec_sub, hhe, hqz, had_had, hlo, hhi, two_smul]
    abel

/-- **The slice doubles the form**: `sliceMap v · sliceMap v' = 2 (v · v')`, so the slice is `√2 · BW₁₆` in the form
`¼ u · u'` of the Turyn lattice. -/
theorem turyn_slice_dot (v v' : Fin 16 → ℤ) : sliceMap v ⬝ᵥ sliceMap v' = 2 * (v ⬝ᵥ v') := by
  have hd : v ⬝ᵥ v' = RH.DoublingLadder.lo (m := 3) v ⬝ᵥ RH.DoublingLadder.lo (m := 3) v' +
      RH.DoublingLadder.hi (m := 3) v ⬝ᵥ RH.DoublingLadder.hi (m := 3) v' := RH.DoublingLadder.dot_halves (m := 3) v v'
  have hg : sliceMap v ⬝ᵥ sliceMap v' =
      (RH.Turyn.had *ᵥ RH.DoublingLadder.lo (m := 3) v) ⬝ᵥ (RH.Turyn.had *ᵥ RH.DoublingLadder.lo (m := 3) v') +
        (RH.Turyn.had *ᵥ RH.DoublingLadder.hi (m := 3) v) ⬝ᵥ (RH.Turyn.had *ᵥ RH.DoublingLadder.hi (m := 3) v') +
        (0 : Fin 8 → ℤ) ⬝ᵥ (0 : Fin 8 → ℤ) :=
    RH.Turyn.dot_glue3 _ _ _ _ _ _
  rw [hg, had_dot, had_dot, hd, zero_dotProduct]
  ring

/-- **4320 minimal vectors of Leech lie in one `BW₁₆` slice.** The vectors of the Turyn lattice with third block zero
and `¼ u · u = 4` are the slice images of the 4320 minimal vectors of `BW₁₆` (`RH.PlaneJoins.bw16_min_ncard`), through
the bijection `sliceMap`. -/
theorem turyn_slice_min_ncard :
    {u : Fin 24 → ℤ | u ∈ RH.Turyn.leechT ∧ RH.CodeLadder.blk (k := 3) (n := 8) 2 u = 0 ∧ u ⬝ᵥ u = 16}.ncard =
      4320 := by
  have hinj : Function.Injective sliceMap := by
    intro v v' h
    have h0 := congrArg (RH.CodeLadder.blk (k := 3) (n := 8) 0) h
    have h1 := congrArg (RH.CodeLadder.blk (k := 3) (n := 8) 1) h
    simp only [sliceMap, RH.Turyn.blk_glue3, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact RH.DoublingLadder.ext_halves (m := 3) (had_injective h0) (had_injective h1)
  have hset : {u : Fin 24 → ℤ | u ∈ RH.Turyn.leechT ∧ RH.CodeLadder.blk (k := 3) (n := 8) 2 u = 0 ∧ u ⬝ᵥ u = 16} =
      sliceMap '' {v : Fin 16 → ℤ | v ∈ RH.PlaneJoins.bw16 ∧ v ⬝ᵥ v = 8} := by
    ext u
    constructor
    · rintro ⟨hu, h2, hn⟩
      obtain ⟨a, ha, b, hb, x, hx, hux⟩ := hu
      rw [hux] at h2
      simp only [RH.Turyn.blk_glue3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
      have hxA : x ∈ RH.Turyn.latA := by
        have e : x = (a + b + x) - a - b := by abel
        rw [e, h2]
        exact sub_mem (sub_mem (zero_mem _) ha) hb
      obtain ⟨z₀, hz₀, hpz⟩ := RH.Turyn.latA_eq_had.1 (add_mem ha hxA)
      obtain ⟨z₁, hz₁, hqz⟩ := RH.Turyn.latA_eq_had.1 (add_mem hb hxA)
      have hsl : sliceMap (RH.DoublingLadder.join (m := 3) z₀ z₁) = u := by
        rw [hux]
        unfold sliceMap
        rw [RH.DoublingLadder.lo_join, RH.DoublingLadder.hi_join, ← hpz, ← hqz, h2]
      have hmem : sliceMap (RH.DoublingLadder.join (m := 3) z₀ z₁) ∈ RH.Turyn.leechT := by
        rw [hsl, hux]
        exact ⟨a, ha, b, hb, x, hx, rfl⟩
      refine ⟨RH.DoublingLadder.join (m := 3) z₀ z₁, ⟨(bw16_eq_turyn_slice _).2 hmem, ?_⟩, hsl⟩
      have hd := turyn_slice_dot (RH.DoublingLadder.join (m := 3) z₀ z₁) (RH.DoublingLadder.join (m := 3) z₀ z₁)
      rw [hsl, hn] at hd
      linarith
    · rintro ⟨v, ⟨hv, hn⟩, rfl⟩
      refine ⟨(bw16_eq_turyn_slice v).1 hv, ?_, ?_⟩
      · show RH.CodeLadder.blk (k := 3) (n := 8) 2 (RH.Turyn.glue3 _ _ 0) = 0
        rw [RH.Turyn.blk_glue3]
        rfl
      · rw [turyn_slice_dot, hn]
        norm_num
  rw [hset, Set.ncard_image_of_injective _ hinj, RH.PlaneJoins.bw16_min_ncard]

end Slice

/-! ## 5. (11.2) as a code statement -/

section Amplituhedron

open Finset RH.OpenAIERH.Tensor RH.CodeLadder RH.AmplituhedronCodes RH.PositiveGeometry RH.ArkaniHamedJoin
  RH.AmplituhedronParity

/-- **The consecutive flip word has weight `k`.** At every point `Y = C · Z` of the tree's `m = 4` amplituhedron where
no term of the consecutive sequence `⟨Y Z₀ Z_{j+1} Z_{j+2} Z_{j+3}⟩` vanishes, its flip word is a binary word of Hamming
weight exactly `k` (`RH.AmplituhedronParity.consecutiveFlips` with `RH.AmplituhedronCodes.nflips_eq_wt`). -/
theorem consecutive_word_weight {k K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ K, bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)) ≠ 0) :
    wt (flip (sgnW (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)))
      K)) = k := by
  rw [← nflips_eq_wt _ _ hnz]
  exact consecutiveFlips k K Z C hk hZ hC hr hnz

/-- **The two flip words have the same weight.** The first sequence `⟨Y Z₀ Z₁ Z₂ Z_j⟩` and the consecutive sequence
read the same `k` as Hamming weights of their flip words. -/
theorem two_words_same_weight {k K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz₁ : ∀ j ≤ K, bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3)) ≠ 0)
    (hnz₂ : ∀ j ≤ K, bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)) ≠ 0) :
    wt (flip (sgnW (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3))) K)) =
      wt (flip (sgnW (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)))
        K)) := by
  rw [amplituhedron_word_four hk hZ hC hr hnz₁, consecutive_word_weight hk hZ hC hr hnz₂]

/-- **The dual twistors' flip word has weight `k`.** The parity-conjugate data `W_a = (Z_{a−1} Z_a Z_{a+1})` of the
projected twistors (`RH.AmplituhedronParity.twistW`) give a first sequence whose flip word has Hamming weight exactly
`k`, where its terms do not vanish (`RH.AmplituhedronParity.amplituhedron_W_flips_k'` with
`RH.AmplituhedronCodes.nflips_eq_wt`). -/
theorem dual_twistor_word {k K : ℕ} (hK : 1 ≤ K) (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ}
    (hZ : PosData Z) {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C) (hr : FullRank C)
    {B : Matrix (Fin (k + 4)) (Fin (k + 4)) ℝ} (hB : 0 < B.det) (hY : ∀ i, B (Fin.castAdd 4 i) = (C * Z) i)
    (h1 : bracketFour (C * Z) (rowN Z (K + 2)) (rowN Z (K + 3)) (rowN Z 0) (rowN Z 1) ≠ 0)
    (h2 : bracketFour (C * Z) (rowN Z (K + 3)) (rowN Z 0) (rowN Z 1) (rowN Z 2) ≠ 0)
    (hnz : ∀ j ≤ K, bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)) ≠ 0)
    (hW : ∀ i ≤ K, br4 (twistW (fun a => proj B (rowN Z a)) (K + 4) (K + 3)) (twistW (fun a => proj B (rowN Z a)) (K + 4) 0)
      (twistW (fun a => proj B (rowN Z a)) (K + 4) 1) (twistW (fun a => proj B (rowN Z a)) (K + 4) (i + 2)) ≠ 0) :
    wt (flip (sgnW (fun i => br4 (twistW (fun a => proj B (rowN Z a)) (K + 4) (K + 3))
      (twistW (fun a => proj B (rowN Z a)) (K + 4) 0) (twistW (fun a => proj B (rowN Z a)) (K + 4) 1)
      (twistW (fun a => proj B (rowN Z a)) (K + 4) (i + 2))) K)) = k := by
  rw [← nflips_eq_wt _ _ hW]
  exact amplituhedron_W_flips_k' hK hk hZ hC hr hB hY h1 h2 hnz

/-- **At 27 particles the consecutive word is a Golay coset leader.** Twenty-four consecutive brackets give a flip word
of length 23; for `k ≤ 3` the only Golay word within three flips of it is `0` (`RH.AmplituhedronParity.leader_of_perfect`
with `RH.AmplituhedronCodes.golay23_perfect`). -/
theorem consecutive_golay_leader {k : ℕ} (hk3 : k ≤ 3) {Z : Matrix (Fin (23 + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (23 + 4)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ 23, bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)) ≠ 0)
    {c : Fin 23 → ZMod 2} (hc : c ∈ rowCode golay23Gen)
    (hw : wt (flip (sgnW (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z (j + 1)) (rowN Z (j + 2)) (rowN Z (j + 3)))
      23) + c) ≤ 3) :
    c = 0 :=
  leader_of_perfect golay23_perfect (by rw [consecutive_word_weight (by omega) hZ hC hr hnz]; exact hk3) hc hw

end Amplituhedron

/-! ## 6. Henry's bounded affine permutations are the paper's decorated permutations -/

section Positroid

open AmplituhedronABL

/-- The sum of a list of values over `0, …, n − 1` is the `Finset` sum. -/
theorem list_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- The window `[σ(0), …, σ(n − 1)]` of one of Henry's bounded affine permutations, as natural numbers. -/
def bapWindow {k n : ℕ} (F : BAP k n) : List ℕ := (List.range n).map fun i : ℕ => (F.f (i : ℤ)).toNat

theorem bap_nonneg {k n : ℕ} (F : BAP k n) (i : ℕ) : (0 : ℤ) ≤ F.f i :=
  le_trans (Int.natCast_nonneg i) (F.bounded_lo i)

theorem bapWindow_getD {k n : ℕ} (F : BAP k n) {i : ℕ} (hi : i < n) : (bapWindow F).getD i 0 = (F.f i).toNat := by
  simp [bapWindow, hi]

/-- Whether the hook of `i` wraps past `n`. -/
def bapWrap {k n : ℕ} (F : BAP k n) (i : ℕ) : ℤ := if (n : ℤ) ≤ F.f i then 1 else 0

/-- The residue of `σ(i)`: `σ(i)` less `n` if it wraps. -/
def bapRes {k n : ℕ} (F : BAP k n) (i : ℕ) : ℤ := F.f i - n * bapWrap F i

theorem bapRes_bounds {k n : ℕ} (F : BAP k n) {i : ℕ} (hi : i < n) : 0 ≤ bapRes F i ∧ bapRes F i < n := by
  have h1 := F.bounded_lo i
  have h2 := F.bounded_hi i
  unfold bapRes bapWrap
  split_ifs <;> omega

theorem bapRes_emod {k n : ℕ} (F : BAP k n) {i : ℕ} (hi : i < n) : F.f i % n = bapRes F i := by
  have hb := bapRes_bounds F hi
  rw [show F.f i = bapRes F i + n * bapWrap F i by unfold bapRes; ring, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hb.1 hb.2]

theorem bapRes_inj {k n : ℕ} (F : BAP k n) {i j : ℕ} (hi : i < n) (hj : j < n) (h : bapRes F i = bapRes F j) :
    i = j := by
  unfold bapRes bapWrap at h
  split_ifs at h
  · have e := F.injective (show F.f (i : ℤ) = F.f (j : ℤ) by linarith)
    exact_mod_cast e
  · have e := F.injective (show F.f (i : ℤ) = F.f ((j : ℤ) + 1 * n) by rw [F.periodic_mul]; linarith)
    omega
  · have e := F.injective (show F.f (i : ℤ) = F.f ((j : ℤ) + (-1) * n) by rw [F.periodic_mul]; linarith)
    omega
  · have e := F.injective (show F.f (i : ℤ) = F.f (j : ℤ) by linarith)
    exact_mod_cast e

/-- Henry's wrap count `countRange` is the number of hooks that wrap. -/
theorem bap_wrap_sum {k n : ℕ} (F : BAP k n) : ∑ i ∈ Finset.range n, bapWrap F i = k := by
  have key : ∀ len : ℕ, (countRange (fun x => decide ((n : ℤ) ≤ F.f x)) 0 len : ℤ) =
      ∑ i ∈ Finset.range len, bapWrap F i := by
    intro len
    induction len with
    | zero => simp [countRange_zero]
    | succ len ih =>
      rw [countRange_succ_right, Finset.sum_range_succ, ← ih]
      unfold bapWrap
      simp only [zero_add, decide_eq_true_eq]
      split_ifs <;> push_cast <;> ring
  rw [← key, F.wrap_total]

/-- The residues are a permutation of `0, …, n − 1`, so they sum to `Σ i`. -/
theorem bap_res_sum {k n : ℕ} (F : BAP k n) : ∑ i ∈ Finset.range n, bapRes F i = ∑ i ∈ Finset.range n, (i : ℤ) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ i < n, (g i : ℤ) = bapRes F i :=
    ⟨fun i => (bapRes F i).toNat, fun i hi => Int.toNat_of_nonneg (bapRes_bounds F hi).1⟩
  have hmaps : ∀ i ∈ Finset.range n, g i ∈ Finset.range n := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    have h1 := hg i hi
    have h2 := (bapRes_bounds F hi).2
    omega
  have hinj : Set.InjOn g (Finset.range n) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact bapRes_inj F hi hj (by rw [← hg i hi, ← hg j hj, hij])
  have himg : (Finset.range n).image g = Finset.range n :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmaps) (by rw [Finset.card_image_of_injOn hinj])
  calc ∑ i ∈ Finset.range n, bapRes F i = ∑ i ∈ Finset.range n, ((g i : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun i hi => (hg i (Finset.mem_range.1 hi)).symm
    _ = ∑ y ∈ (Finset.range n).image g, (y : ℤ) := (Finset.sum_image hinj).symm
    _ = ∑ i ∈ Finset.range n, (i : ℤ) := by rw [himg]

/-- `Σ (σ(i) − i) = k n` for Henry's `k`. -/
theorem bap_exc_int {k n : ℕ} (F : BAP k n) : ∑ i ∈ Finset.range n, (F.f i - i) = (k : ℤ) * n := by
  have hs : ∀ i ∈ Finset.range n, F.f i - i = bapRes F i + n * bapWrap F i - i := by
    intro i _
    unfold bapRes
    ring
  rw [Finset.sum_congr rfl hs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, bap_res_sum,
    bap_wrap_sum]
  ring

/-- **Every bounded affine permutation of Henry's library is a decorated permutation of the paper.** The window of
`F : AmplituhedronABL.BAP k n` lies in `RH.PositroidBoundary.cells k n` (`RH.PositroidBoundary.mem_cells_iff`): its
values are in range, its residues are distinct (periodicity and injectivity), and its excedance is `k n`, Henry's wrap
count `k` (`wrap_total`). -/
theorem bapWindow_mem_cells {k n : ℕ} (F : BAP k n) : bapWindow F ∈ RH.PositroidBoundary.cells k n := by
  rw [RH.PositroidBoundary.mem_cells_iff]
  have hlen : (bapWindow F).length = n := by simp [bapWindow]
  refine ⟨hlen, fun j hj => ?_, ?_, ?_⟩
  · rw [hlen] at hj
    rw [bapWindow_getD F hj]
    have h1 := F.bounded_lo j
    have h2 := F.bounded_hi j
    have e := Int.toNat_of_nonneg (bap_nonneg F j)
    generalize (F.f j).toNat = t at e ⊢
    constructor <;> omega
  · rw [bapWindow, List.map_map]
    refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    simp only [Function.comp_apply] at hij
    have hc : (((F.f i).toNat % n : ℕ) : ℤ) = (((F.f j).toNat % n : ℕ) : ℤ) := by rw [hij]
    rw [Int.natCast_emod, Int.natCast_emod, Int.toNat_of_nonneg (bap_nonneg F i), Int.toNat_of_nonneg (bap_nonneg F j),
      bapRes_emod F hi, bapRes_emod F hj] at hc
    exact bapRes_inj F hi hj hc
  · show RH.PositroidBoundary.exc (bapWindow F) = k * n
    unfold RH.PositroidBoundary.exc
    rw [hlen, list_sum_range]
    have hs : ∑ i ∈ Finset.range n, ((bapWindow F).getD i 0 - i) = ∑ i ∈ Finset.range n, ((F.f i).toNat - i) :=
      Finset.sum_congr rfl fun i hi => by rw [bapWindow_getD F (Finset.mem_range.1 hi)]
    rw [hs]
    have hterm : ∀ i ∈ Finset.range n, (((F.f i).toNat - i : ℕ) : ℤ) = F.f i - i := by
      intro i _
      have e := Int.toNat_of_nonneg (bap_nonneg F i)
      have hle : (i : ℤ) ≤ ((F.f i).toNat : ℤ) := by rw [e]; exact F.bounded_lo i
      rw [Nat.cast_sub (by exact_mod_cast hle), e]
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [Finset.sum_congr rfl hterm, bap_exc_int]

/-- The window determines the permutation. -/
theorem bap_f_eq_of_window {k n : ℕ} {F G : BAP k n} (h : bapWindow F = bapWindow G) : F.f = G.f := by
  have hn0 : (0 : ℤ) < n := by have := F.hn; omega
  have hw : ∀ i < n, F.f i = G.f i := by
    intro i hi
    have e := congrArg (fun l => l.getD i 0) h
    simp only [bapWindow_getD F hi, bapWindow_getD G hi] at e
    rw [← Int.toNat_of_nonneg (bap_nonneg F i), ← Int.toNat_of_nonneg (bap_nonneg G i), e]
  funext x
  have hx : x = x % n + (x / n) * n := (Int.emod_add_ediv_mul x n).symm
  rw [hx, F.periodic_mul, G.periodic_mul]
  have hr0 := Int.emod_nonneg x hn0.ne'
  have hr1 := Int.emod_lt_of_pos x hn0
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = x % n := ⟨(x % n).toNat, Int.toNat_of_nonneg hr0⟩
  have hrn : (r : ℤ) < n := by rw [hr]; exact hr1
  rw [← hr, hw r (by exact_mod_cast hrn)]

/-- **Henry's structure carries at most the 33 cells of `Gr≥0(2, 4)`**: its bounded affine permutations of type `(2, 4)`
have at most 33 distinct maps (`RH.PositroidBoundary.card_two_four`). -/
theorem bap_two_four_ncard : Set.ncard {g : ℤ → ℤ | ∃ F : BAP 2 4, F.f = g} ≤ 33 := by
  let φ : (ℤ → ℤ) → List ℕ := fun g => (List.range 4).map fun i : ℕ => (g (i : ℤ)).toNat
  have hinj : Set.InjOn φ {g : ℤ → ℤ | ∃ F : BAP 2 4, F.f = g} := by
    rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ h
    exact bap_f_eq_of_window h
  have himg : φ '' {g : ℤ → ℤ | ∃ F : BAP 2 4, F.f = g} ⊆
      ((RH.PositroidBoundary.cells 2 4).toFinset : Set (List ℕ)) := by
    rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩
    rw [Finset.mem_coe, List.mem_toFinset]
    exact bapWindow_mem_cells F
  calc Set.ncard {g : ℤ → ℤ | ∃ F : BAP 2 4, F.f = g}
      = (φ '' {g : ℤ → ℤ | ∃ F : BAP 2 4, F.f = g}).ncard := hinj.ncard_image.symm
    _ ≤ ((RH.PositroidBoundary.cells 2 4).toFinset : Set (List ℕ)).ncard :=
        Set.ncard_le_ncard himg (Finset.finite_toSet _)
    _ = (RH.PositroidBoundary.cells 2 4).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (RH.PositroidBoundary.cells 2 4).length := List.toFinset_card_le _
    _ = 33 := RH.PositroidBoundary.card_two_four

end Positroid

/-! ## 7. The kissing number of every extremal lattice from one slope -/

section Kissing

open scoped FourierTransform
open FourierTransform SPPort.MagicFunction.g.CohnElkies

/-- **Every extremal lattice of `ℝ⁸` has 240 minimal vectors, by the slope.** A lattice of covolume 1 whose nonzero
vectors all have length at least `√2` has exactly 240 vectors of length `√2`: the kissing law
(`RH.KissingSlope.kissing_law_profile`) for Viazovska's function `g`, tight on such a lattice, gives
`N · 4 g_u′(2) = −8`, and `g_u′(2) = −1/120` (`RH.KissingSlope.gRadial_slope`). No classification of the lattice is used. -/
theorem kissing_eight_of_extremal (L : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1) (hmin : ∀ w ∈ L, w ≠ 0 → Real.sqrt 2 ≤ ‖w‖) :
    {v : EuclideanSpace ℝ (Fin 8) | v ∈ L ∧ ‖v‖ ^ 2 = 2}.ncard = 240 := by
  have hmin2 : ∀ v ∈ L, v ≠ 0 → (2 : ℝ) ≤ ‖v‖ ^ 2 := by
    intro v hv h0
    have h := hmin v hv h0
    nlinarith [mul_le_mul h h (Real.sqrt_nonneg 2) (norm_nonneg v),
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have htight : (ZLattice.covolume L : ℂ) * SPPort.g 0 = 𝓕 SPPort.g 0 := by
    rw [hU, SPPort.g_zero, RH.KissingSlope.fourier_g_origin]
    simp
  have h := RH.KissingSlope.kissing_law_profile L SPPort.g g_real g_real_fourier (m := 2) hmin2
    g_nonpos_of_norm_sq_ge_two (fun x => fourier_g_nonneg x) htight gRadial g_apply_eq_gRadial_norm_sq
    gRadial.differentiableAt
  rw [RH.KissingSlope.gRadial_slope, SPPort.g_zero] at h
  have h' : (({v : EuclideanSpace ℝ (Fin 8) | v ∈ L ∧ ‖v‖ ^ 2 = 2}.ncard : ℕ) : ℂ) = 240 := by
    push_cast at h
    linear_combination (-30 : ℂ) * h
  exact_mod_cast h'

/-- **Every lattice of covolume 1 isometric to `E8` has 240 minimal vectors, by the slope**: HermiteJoin's
characterisation (`RH.HermiteJoin.e8_extremal_iff`) gives the extremal hypothesis. -/
theorem kissing_eight_of_isometric (L : Submodule ℤ (EuclideanSpace ℝ (Fin 8))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hU : ZLattice.covolume L = 1)
    (hL : ∃ e : EuclideanSpace ℝ (Fin 8) ≃ᵢ EuclideanSpace ℝ (Fin 8),
      e '' (L : Set (EuclideanSpace ℝ (Fin 8))) = (SPPort.E8Lattice : Set (EuclideanSpace ℝ (Fin 8)))) :
    {v : EuclideanSpace ℝ (Fin 8) | v ∈ L ∧ ‖v‖ ^ 2 = 2}.ncard = 240 :=
  kissing_eight_of_extremal L hU ((RH.HermiteJoin.e8_extremal_iff L hU).2 hL)

open SPPort.SpherePacking.Dim24 in
/-- **Every extremal lattice of `ℝ²⁴` has 196560 minimal vectors, by the slope.** A lattice of covolume 1 whose nonzero
vectors all have length at least 2 has exactly 196560 vectors of length 2: the kissing law
(`RH.KissingSlope.kissing_law`) for the Cohn–Kumar–Miller–Radchenko–Viazovska function `f`, tight on such a lattice,
gives `N · 2 f′(2) = −24`, and `f′(2) = −1/16380` (Math Inc's `fRadial_hasDerivAt_two`). No classification of the lattice
is used. -/
theorem kissing_twentyfour_of_extremal (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L]
    [IsZLattice ℝ L] (hU : ZLattice.covolume L = 1) (hmin : ∀ w ∈ L, w ≠ 0 → 2 ≤ ‖w‖) :
    RH.PlaneJoins.rR L 2 = 196560 := by
  have hmin4 : ∀ v ∈ L, v ≠ 0 → 2 * ((2 : ℕ) : ℝ) ≤ ‖v‖ ^ 2 := by
    intro v hv h0
    have h := hmin v hv h0
    push_cast
    nlinarith [norm_nonneg v]
  have htight : (ZLattice.covolume L : ℂ) * f 0 = 𝓕 f 0 := by
    rw [hU, f_zero, RH.KissingSlope.fhat_zero]
    simp
  have h := RH.KissingSlope.kissing_law L f f_real RH.KissingSlope.leech_fhat_real hmin4
    RH.KissingSlope.f_nonpos_beyond RH.KissingSlope.leech_fhat_nonneg htight
  have hshell : ∀ v : L, (if ‖(v : EuclideanSpace ℝ (Fin 24))‖ ^ 2 = 2 * ((2 : ℕ) : ℝ) then
      RH.KissingSlope.euler f v else 0) =
      (if ‖(v : EuclideanSpace ℝ (Fin 24))‖ ^ 2 = 2 * ((2 : ℕ) : ℝ) then 2 * deriv fRadial 2 else 0) := by
    intro v
    by_cases hs : ‖(v : EuclideanSpace ℝ (Fin 24))‖ ^ 2 = 2 * ((2 : ℕ) : ℝ)
    · rw [if_pos hs, if_pos hs, RH.KissingSlope.euler_f,
        show ‖(v : EuclideanSpace ℝ (Fin 24))‖ = 2 by
          rw [RH.KissingSlope.norm_eq_sqrt hs, RH.KissingSlope.sqrt_two_mul_two]]
      push_cast
      ring
    · rw [if_neg hs, if_neg hs]
  rw [tsum_congr hshell, RH.KissingSlope.tsum_shell, f_zero, fRadial_hasDerivAt_two.deriv] at h
  have h' : (RH.PlaneJoins.rR L 2 : ℂ) = 196560 := by
    push_cast at h
    linear_combination (-8190 : ℂ) * h
  exact_mod_cast h'

/-- **Every lattice of covolume 1 isometric to Leech has 196560 minimal vectors, by the slope**: HermiteJoin's
characterisation (`RH.HermiteJoin.min_two_iff_leech`) gives the extremal hypothesis. -/
theorem kissing_twentyfour_of_isometric (L : Submodule ℤ (EuclideanSpace ℝ (Fin 24))) [DiscreteTopology L]
    [IsZLattice ℝ L] (hU : ZLattice.covolume L = 1)
    (hL : ∃ e : EuclideanSpace ℝ (Fin 24) ≃ᵢ EuclideanSpace ℝ (Fin 24),
      e '' (L : Set (EuclideanSpace ℝ (Fin 24))) =
        (SPPort.SpherePacking.Dim24.LeechLattice : Set (EuclideanSpace ℝ (Fin 24)))) :
    RH.PlaneJoins.rR L 2 = 196560 :=
  kissing_twentyfour_of_extremal L hU ((RH.HermiteJoin.min_two_iff_leech L hU).2 hL)

end Kissing

end RH.TreeStitch.LinksCodes

end

#print axioms RH.TreeStitch.LinksCodes.cyc3_apply
#print axioms RH.TreeStitch.LinksCodes.had24_cyc3
#print axioms RH.TreeStitch.LinksCodes.turynMap_cyc3
#print axioms RH.TreeStitch.LinksCodes.slot_cycle_leechInt
#print axioms RH.TreeStitch.LinksCodes.turyn_shell_octad
#print axioms RH.TreeStitch.LinksCodes.turyn_shell_tower
#print axioms RH.TreeStitch.LinksCodes.stabilityCombMass_eq
#print axioms RH.TreeStitch.LinksCodes.farFloor_le_rungPrice
#print axioms RH.TreeStitch.LinksCodes.flipJ_zero_eq_had
#print axioms RH.TreeStitch.LinksCodes.bw16_eq_turyn_slice
#print axioms RH.TreeStitch.LinksCodes.turyn_slice_dot
#print axioms RH.TreeStitch.LinksCodes.turyn_slice_min_ncard
#print axioms RH.TreeStitch.LinksCodes.consecutive_word_weight
#print axioms RH.TreeStitch.LinksCodes.two_words_same_weight
#print axioms RH.TreeStitch.LinksCodes.dual_twistor_word
#print axioms RH.TreeStitch.LinksCodes.consecutive_golay_leader
#print axioms RH.TreeStitch.LinksCodes.bapWindow_mem_cells
#print axioms RH.TreeStitch.LinksCodes.bap_f_eq_of_window
#print axioms RH.TreeStitch.LinksCodes.bap_two_four_ncard
#print axioms RH.TreeStitch.LinksCodes.kissing_eight_of_extremal
#print axioms RH.TreeStitch.LinksCodes.kissing_eight_of_isometric
#print axioms RH.TreeStitch.LinksCodes.kissing_twentyfour_of_extremal
#print axioms RH.TreeStitch.LinksCodes.kissing_twentyfour_of_isometric
