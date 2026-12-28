import Vendor.Whole.Dec25.YmChainJoins.SliceRatio
import Vendor.Whole.Dec25.YmChainJoins.FixedBox
import OpenaiYm.ChallengeSpec

/-!
# The open part of the Yang–Mills chain as one statement

Links 5 and 6 of `LIVE_PROOF.md` §2, joined.

**What `SmallBox` gives of link 6.** At the reference coupling `bar` ym_gap asks two things: `FoldTrajectory.RatioBaseAt` (one
ratio of the slice spectra on every large torus) and `LeeYangBase.DoublingBoundAt` (the cube's doubling defect is bounded).
* `uniformGap_implies_ratioBase`, `smallBox_implies_ratioBase`: the first follows from `UniformGap`, so from `SmallBox`.
* **`doublingDefect_le_one`**, `smallBox_implies_doublingBound`: the second follows from `SmallBox` too.
So both inputs at `bar` are one input, one box.

**What is left of link 6**: `RatioCompression` and `HalfCompression`, one block of their schedule at the running coupling.

**`ChainOpen`** is `SmallBox` at every reference coupling with these two. `jointExistenceWithGapAt_of_chainOpen` takes it to
OpenAI's existence statement with a mass gap at `SU(n + 1)`, through ym_gap's own theorem (`YmGapDoor`), and
`jointExistenceWithGap_of_chainOpen` to every simple group, with the other groups as the named input `OtherGroups`.

**What is a hypothesis and why.** OpenAI's internal family `YM.Family` and ym_gap's modules over it are not at this pin. So
`Levels` carries the data of a family that ym_gap's four statements read, `Fam` is a parameter standing for the set of the
families with `C.Makes`, and `YmGapDoor` is the per-group content of `LeeYangBase.jointExistenceWithGapConnected_of_leeYangBase`, a theorem of
ym_gap in its own build, a hypothesis here. For `Fam` empty `ChainOpen` is void and all the content is in `YmGapDoor`: the
statement means what it says only when `Fam` is ym_gap's.

**At SU(3) one input is enough** (2026-12-28): `RH.OneTorusChain.ChainOpen₃` (`Vendor/Whole/Dec28/OneTorusChain/ChainSU3.lean`), one torus at its own coupling,
through ym_gap's one-input door. `ChainOpen` stays as the form with the levels.

Restated verbatim up to `Levels`, with source: `RatioCompression`, `RatioBase` (`.lake/ym_gap/YMGap/FoldTrajectory.lean:53, 64`),
`HalfCompression`, `halfDefect` (`HalfPeriodDoor.lean:284, 279`), `corr` (`CompressionDoor.lean:287`), `doublingDefect`
(`StiffnessDoor.lean:77`), `DoublingBound` (`LeeYangBase.lean:66`), `belowGap`, `HasMassGap`, `JointExistenceWithGap`
(`MassGap.lean`), `JointExistenceWithGapAt` (`ConnectedStart.lean:45`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.YmChainJoins

open Filter StatementsV3 RH.TransferOperator RH.OneBox RH.OpenaiLawBridge YangMills YangMills.SpecialUnitary

/-! ## The doubling defect of the cube, from one box -/

/-- `log Z / volume` does not increase with the side of the cube. -/
theorem log_four_le {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (h : Box Z) {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    (p : ℝ) ^ 4 * Real.log (Z q q q q) ≤ (q : ℝ) ^ 4 * Real.log (Z p p p p) := by
  have h1 := h.log_cube_le q hp hpq
  have h2 := (h.spec p p p).log_le (fun _ => h.pos _ _ _ _) hp hpq
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  calc (p : ℝ) ^ 4 * Real.log (Z q q q q) = p * ((p : ℝ) ^ 3 * Real.log (Z q q q q)) := by ring
    _ ≤ p * ((q : ℝ) ^ 3 * Real.log (Z q p p p)) := mul_le_mul_of_nonneg_left h1 hp0
    _ = (q : ℝ) ^ 3 * (p * Real.log (Z q p p p)) := by ring
    _ ≤ (q : ℝ) ^ 3 * (q * Real.log (Z p p p p)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- One doubling of a cube at the scales of a small box. -/
theorem dyadic_defect {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (h : Box Z) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80)
    (h0 : 1 - u ≤ Z (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2) (k : ℕ) :
    16 * Real.log (Z (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀))) -
      Real.log (Z (2 * (2 * (2 ^ k * L₀))) (2 * (2 * (2 ^ k * L₀))) (2 * (2 * (2 ^ k * L₀))) (2 * (2 * (2 ^ k * L₀)))) ≤
        1 / 79 := by
  have hM : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hx0 : 0 ≤ (80 * u) ^ 2 ^ k := by positivity
  have hx1 : (80 * u) ^ 2 ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hw := h.whole hM (v := 1 / 80 * (80 * u) ^ 2 ^ k) (by positivity) (by linarith) (h.scales hL₀ hu0 hu h0 k)
  set P := Z (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀)) (2 * (2 ^ k * L₀))
  have hP : 0 < P := h.pos _ _ _ _
  have h1 : 79 / 80 * P ^ 16 ≤ Z (2 * (2 * (2 ^ k * L₀))) (2 * (2 * (2 ^ k * L₀))) (2 * (2 * (2 ^ k * L₀)))
      (2 * (2 * (2 ^ k * L₀))) :=
    (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)).trans hw
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
  have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 79 / 80 by norm_num)
  norm_num at h2 h3 ⊢
  linarith

/-- **From one small box the doubling defect of every larger cube is at most `1`** (the proof gives `0.014`). -/
theorem doubling_le_one {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hbox : boxDefect N β L₀ < 1 / 80) {m : ℕ}
    (hm : 2 * L₀ ≤ m) :
    Real.log (boxZ N β m m m m) - Real.log (boxZ N β (2 * m) (2 * m) (2 * m) (2 * m)) / 16 ≤ 1 := by
  have h := box_boxZ N hβ
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hbox (by norm_num : (0 : ℝ) < 1 / 80))
  have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
  have h0 : 1 - u ≤ boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 := by
    have := (le_max_left _ _).trans hu1.le
    unfold boxDefect at this
    linarith
  have hq : m / (2 * L₀) ≠ 0 := (Nat.div_pos hm (by omega)).ne'
  set k := Nat.log 2 (m / (2 * L₀)) with hk
  have l1 : 2 ^ k * (2 * L₀) ≤ m := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 hq)
  have l2 : m < 2 ^ (k + 1) * (2 * L₀) := (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have d1 := dyadic_defect h hL₀ hu0.le hu2.le h0 k
  have d2 := dyadic_defect h hL₀ hu0.le hu2.le h0 (k + 1)
  have e1 : 2 ^ (k + 1) * L₀ = 2 * (2 ^ k * L₀) := by ring
  rw [e1] at d2
  set P := 2 * (2 ^ k * L₀) with hP
  have p1 : P ≤ m := by rw [hP]; linarith [show 2 ^ k * (2 * L₀) = 2 * (2 ^ k * L₀) by ring]
  have p2 : m ≤ 2 * P := by
    have : 2 ^ (k + 1) * (2 * L₀) = 2 * P := by rw [hP]; ring
    omega
  have hP2 : 2 ≤ P := by
    have : 1 ≤ 2 ^ k * L₀ := Nat.mul_pos (by positivity) (by omega)
    omega
  have k1 := log_four_le h hP2 p1
  have k2 := log_four_le h (p := 2 * m) (q := 2 * (2 * P)) (by omega) (by omega)
  set a := Real.log (boxZ N β P P P P)
  set b := Real.log (boxZ N β (2 * P) (2 * P) (2 * P) (2 * P))
  set c := Real.log (boxZ N β (2 * (2 * P)) (2 * (2 * P)) (2 * (2 * P)) (2 * (2 * P)))
  set x := Real.log (boxZ N β m m m m)
  set y := Real.log (boxZ N β (2 * m) (2 * m) (2 * m) (2 * m))
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  push_cast at k2
  -- `P⁴ (x - y/16) ≤ m⁴ (a - c/256)` and `a - c/256 ≤ (1/79)(17/256)`, `m⁴ ≤ 16 P⁴`
  have hmP : (m : ℝ) ^ 4 ≤ 16 * (P : ℝ) ^ 4 := by
    have : (m : ℝ) ≤ 2 * P := by exact_mod_cast p2
    calc (m : ℝ) ^ 4 ≤ (2 * P) ^ 4 := pow_le_pow_left₀ hm0.le this 4
      _ = _ := by ring
  have hX : a - c / 256 ≤ 1 / 79 * (17 / 256) := by linarith
  have h5 : (m : ℝ) ^ 4 * (a - c / 256) ≤ 16 * (P : ℝ) ^ 4 * (1 / 79 * (17 / 256)) :=
    (mul_le_mul_of_nonneg_left hX (by positivity)).trans (mul_le_mul_of_nonneg_right hmP (by norm_num))
  have h6 : (P : ℝ) ^ 4 * (x - y / 16) ≤ (P : ℝ) ^ 4 * 1 := by
    have hP4 : 0 < (P : ℝ) ^ 4 := by positivity
    nlinarith
  exact le_of_mul_le_mul_left h6 (by positivity)

/-! ## ym_gap's statements at `SU(n + 1)` -/

/-- What ym_gap's statements read of a family `C : YM.Family G`: `bar = C.path.levels.clock.bar`, `block = C.S.block`,
`period = C.S.period`, `side m p = C.S.side m p`, `beta N p m = C.path.β N p m`, `unit` = `C.path.levels.clock.kernel.penalty = 1`. -/
structure Levels where
  bar : ℝ
  bar_pos : 0 < bar
  block : ℕ → YM.Lattice.Side
  period : ℕ → YM.Lattice.Side
  side : ℕ → ℕ → YM.Lattice.Side
  beta : ℕ → ℕ → ℕ → ℝ
  unit : Prop

/-- `FoldTrajectory.RatioCompressionAt`. -/
def RatioCompression (G : YM.Gauge) (Fam : Set Levels) : Prop :=
  ∀ C ∈ Fam, C.unit → ∃ P₁ : ℕ,
    ∀ N p m : ℕ, P₁ ≤ (C.period p).val → m < N → ∀ δ : ℝ, 0 < δ →
      SliceRatio G (C.beta N p m) (C.side m p) (Real.exp (-δ)) →
        SliceRatio G (C.beta N p (m + 1)) (C.side (m + 1) p) (Real.exp (-(δ / ((C.block m : ℕ+) : ℕ))))

/-- `FoldTrajectory.RatioBaseAt`. -/
def RatioBase (G : YM.Gauge) (Fam : Set Levels) : Prop :=
  ∀ C ∈ Fam, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ (C.period p).val →
    SliceRatio G C.bar (C.period p) (Real.exp (-δ₀))

/-- `HalfPeriodDoor.Ph`: the doubling defect in time at half the own period (`SliceDoubling.defect` at `n/2`). -/
def halfDefect (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) : ℝ :=
  2 * Real.log (YangMills.SliceGaussLaw.periodZ (G := G) (n := n) YM.timeAxis β (n.val / 2)).re -
    Real.log (YangMills.SliceGaussLaw.periodZ (G := G) (n := n) YM.timeAxis β (2 * (n.val / 2))).re

/-- `CompressionDoor.corr`. -/
def corr (C a : ℝ) (k : YM.Lattice.Side) : ℝ := C * Real.goldenRatio ^ (-(a * ((k : ℕ) : ℝ)))

/-- `HalfPeriodDoor.HalfTrajectoryCompressionAt`. -/
def HalfCompression (G : YM.Gauge) (Fam : Set Levels) (Cv a : ℝ) : Prop :=
  ∀ C ∈ Fam, C.unit → ∃ P₁ : ℕ, ∀ N p m : ℕ, P₁ ≤ (C.period p).val → m < N →
    halfDefect G (C.beta N p (m + 1)) (C.side (m + 1) p) ≤
      halfDefect G (C.beta N p m) (C.side m p) + corr Cv a (C.side m p)

/-- `StiffnessDoor.doublingDefect`. -/
def doublingDefect (G : YM.Gauge) (n : YM.Lattice.Side) (β : ℝ) : ℝ :=
  Real.log (YM.Wilson.partition G n β) - Real.log (YM.Wilson.partition G (2 * n) β) / 16

/-- `LeeYangBase.DoublingBoundAt`. -/
def DoublingBound (G : YM.Gauge) (B : ℝ) : Prop :=
  ∃ L : ℝ, ∃ N₀ : ℕ, ∀ m : YM.Lattice.Side, N₀ ≤ m.val → doublingDefect G m B ≤ L

/-! ## One box supplies both inputs at the reference coupling -/

/-- **`UniformGap` at the reference couplings gives ym_gap's `RatioBaseAt`.** -/
theorem uniformGap_implies_ratioBase (n : ℕ) {Fam : Set Levels} (h : ∀ C ∈ Fam, UniformGap (n + 1) C.bar) :
    RatioBase (suGauge n) Fam := fun C hC => by
  obtain ⟨δ, hδ, L₀, hL⟩ := (uniformGap_iff_sliceRatio C.bar_pos.le).1 (h C hC)
  exact ⟨δ, hδ, L₀, fun p hp => hL _ hp⟩

/-- **One small box at each reference coupling gives ym_gap's `RatioBaseAt`.** -/
theorem smallBox_implies_ratioBase (n : ℕ) {Fam : Set Levels} (h : ∀ C ∈ Fam, SmallBox (n + 1) C.bar) :
    RatioBase (suGauge n) Fam :=
  uniformGap_implies_ratioBase n fun C hC => uniformGap_of_smallBox C.bar_pos.le (h C hC)

/-- **From one small box the doubling defect of ym_gap is at most `1` on every large torus.** -/
theorem doublingDefect_le_one (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀)
    (hbox : boxDefect (n + 1) β L₀ < 1 / 80) (m : YM.Lattice.Side) (hm : 2 * L₀ ≤ m.val) :
    doublingDefect (suGauge n) m β ≤ 1 := by
  unfold doublingDefect
  rw [← boxZ_eq_partition, ← boxZ_eq_partition]
  exact doubling_le_one hβ hL₀ hbox hm

/-- **One small box gives ym_gap's `DoublingBoundAt`.** -/
theorem smallBox_implies_doublingBound (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : SmallBox (n + 1) β) :
    DoublingBound (suGauge n) β := by
  obtain ⟨L₀, hL₀, hbox⟩ := h
  exact ⟨1, 2 * L₀, doublingDefect_le_one n hβ hL₀ hbox⟩

/-! ## The target -/

/-- `YangMills.belowGap`: the nonzero momenta of invariant mass below `Δ`. -/
def belowGap (Δ : ℝ) : Set Spacetime := {p | p ≠ 0 ∧ minkowskiSquare p < Δ ^ 2}

/-- `YangMills.WightmanTheory.HasMassGap`. -/
def HasMassGap {H : HilbertSpace} {Labels : FieldLabels} (theory : WightmanTheory H Labels) (Δ : ℝ) : Prop :=
  0 < Δ ∧ theory.energyMomentum.projection (belowGap Δ) = 0

/-- `YangMills.ConnectedStart.JointExistenceWithGapAt`: OpenAI's `JointExistence` at one group, with a mass gap. -/
def JointExistenceWithGapAt (g : GaugeGroup) : Prop := ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ ∃ Δ : ℝ, HasMassGap T.theory Δ

/-- `YangMills.JointExistenceWithGap`. -/
def JointExistenceWithGap : Prop := ∀ g : GaugeGroup, g.IsSimple → JointExistenceWithGapAt g

/-- The target contains OpenAI's theorem. -/
theorem JointExistenceWithGap.toJointExistence (h : JointExistenceWithGap) : JointExistence := fun g hg => by
  obtain ⟨C, hreg, horders⟩ := h g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, hT, -⟩ := horders p hp
  exact ⟨q, hq, T, hT⟩

/-! ## The chain -/

/-- **The open part of the chain at `SU(n + 1)`**: a small box at every reference coupling (link 5), and one block of the
schedule for the ratio and for the half-period defect (link 6). -/
structure ChainOpen (n : ℕ) (Fam : Set Levels) : Prop where
  smallBox : ∀ C ∈ Fam, SmallBox (n + 1) C.bar
  ratio : RatioCompression (suGauge n) Fam
  half : ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ HalfCompression (suGauge n) Fam Cv a

/-- ym_gap's theorem at one group (`LeeYangBase.jointExistenceWithGapConnected_of_leeYangBase`), its four inputs as they stand
there. Proved in ym_gap's build; a hypothesis in this one. -/
def YmGapDoor (n : ℕ) (Fam : Set Levels) (g : GaugeGroup) : Prop :=
  RatioCompression (suGauge n) Fam → RatioBase (suGauge n) Fam →
    (∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ HalfCompression (suGauge n) Fam Cv a) →
      (∀ C ∈ Fam, DoublingBound (suGauge n) C.bar) → JointExistenceWithGapAt g

/-- **`ChainOpen` supplies the four inputs of ym_gap's theorem.** -/
theorem ChainOpen.inputs {n : ℕ} {Fam : Set Levels} (h : ChainOpen n Fam) :
    RatioCompression (suGauge n) Fam ∧ RatioBase (suGauge n) Fam ∧
      (∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ HalfCompression (suGauge n) Fam Cv a) ∧
        ∀ C ∈ Fam, DoublingBound (suGauge n) C.bar :=
  ⟨h.ratio, smallBox_implies_ratioBase n h.smallBox, h.half, fun C hC =>
    smallBox_implies_doublingBound n C.bar_pos.le (h.smallBox C hC)⟩

/-- **Links 5 and 6 in one**: `ChainOpen`, with ym_gap's theorem, gives existence with a mass gap at `SU(n + 1)`. -/
theorem jointExistenceWithGapAt_of_chainOpen {n : ℕ} {Fam : Set Levels} {g : GaugeGroup} (door : YmGapDoor n Fam g)
    (h : ChainOpen n Fam) : JointExistenceWithGapAt g :=
  door h.inputs.1 h.inputs.2.1 h.inputs.2.2.1 h.inputs.2.2.2

/-- The public gauge group `g` is a full `SU(g.n + 1)`. -/
def IsSU (g : GaugeGroup) : Prop := g.image = suSubgroup g.n

/-- The target at the simple groups that are not a full `SU(N)`: the tree's box speaks of `SU(N)` only. It contains ym_gap's
`ComponentsTerminal` (`DoorWiring.lean:57`), the groups with several components. -/
def OtherGroups : Prop := ∀ g : GaugeGroup, g.IsSimple → ¬ IsSU g → JointExistenceWithGapAt g

/-- **The whole chain**: `ChainOpen` at every `SU(N)`, the other groups, and ym_gap's theorem give the target. -/
theorem jointExistenceWithGap_of_chainOpen {Fam : GaugeGroup → Set Levels}
    (door : ∀ g, g.IsSimple → IsSU g → YmGapDoor g.n (Fam g) g)
    (h : ∀ g, g.IsSimple → IsSU g → ChainOpen g.n (Fam g)) (others : OtherGroups) : JointExistenceWithGap := fun g hg => by
  by_cases hs : IsSU g
  · exact jointExistenceWithGapAt_of_chainOpen (door g hg hs) (h g hg hs)
  · exact others g hg hs

/-- **What the fixed-box theorem says to the chain, at `SU(2)`**: for every `B` there is a coupling beyond which the box that
`ChainOpen.smallBox` supplies has `L₀ > B`. -/
theorem ChainOpen.box_grows {Fam : Set Levels} (h : ChainOpen 1 Fam) (B : ℕ) :
    ∃ β₀ : ℝ, ∀ C ∈ Fam, β₀ ≤ C.bar → ∃ L₀ : ℕ, B < L₀ ∧ boxDefect 2 C.bar L₀ < 1 / 80 := by
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.1 (smallBox_side_unbounded B)
  refine ⟨β₀, fun C hC hb => ?_⟩
  obtain ⟨L₀, hL₀, hbox⟩ := h.smallBox C hC
  exact ⟨L₀, hβ₀ _ hb L₀ hL₀ hbox, hbox⟩

end RH.YmChainJoins

#print axioms RH.YmChainJoins.uniformGap_implies_ratioBase
#print axioms RH.YmChainJoins.smallBox_implies_ratioBase
#print axioms RH.YmChainJoins.doublingDefect_le_one
#print axioms RH.YmChainJoins.jointExistenceWithGapAt_of_chainOpen
#print axioms RH.YmChainJoins.jointExistenceWithGap_of_chainOpen
#print axioms RH.YmChainJoins.ChainOpen.box_grows
