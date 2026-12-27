import Vendor.Whole.Dec25.FixedBox.TwoDDoubling
import Vendor.Whole.Dec25.WeakCoupling.TorusBlock
import Vendor.Whole.Dec25.WeakCoupling.OneStep
import Vendor.Whole.Dec27.PurityStep.PurityStep

/-!
# The big table and the small table: one box before and after a blocking step

Tom, 2026-12-27: "so prove it isn't the big billard table adn the small table the same thing", "that has to be a minium
tempature to create mass", "otherwise its just heat", "shoul dbe where the IR/UV divergence is". Step 3 of the plan of the
day: the purity form of the one-step hypothesis against `OneStepAbove`.

**Used by name.** `RH.WeakCoupling.decimation` (the bond-moved doubled lattice is the lattice of half the side with the
weight `mkStep ω`, exactly), `bondMove_le` (bond moving does not decrease the partition function), `partW`, `prodW`,
`partW_relabel`, `partW_one_wilson`, `Dbl`, `dstep`, `move`, `mkStep`, `mkIter`, `mk_reaches` (the flow from Wilson's weight
comes within any factor of the constant weight), `Near`, `e₀`; `RH.OneBox.boxSh`, `boxZ`, `boxDefect`, `SmallBox`,
`uniformGap_of_smallBox`; `RH.FixedBox.fineE2`, `fine2_step`, `shD` (one coordinate of a doubled lattice);
`RH.BoxPurity.defW_wilson`.

**New here.**
* `boxW ω t a b c`: the partition function of the periodic box `t × a × b × c` with the plaquette weight `ω`; for Wilson's
  weight it is `boxZ 2 β t a b c` (`boxW_wilson`). `defB ω L₀`: its box defect `1 − Z(2L₀, 2L₀, 2L₀, 2L₀)/Z(L₀, 2L₀, 2L₀, 2L₀)²`;
  for Wilson's weight it is `boxDefect 2 β L₀` (`defB_wilson`), and `RH.BoxPurity.defW` (`defB_wilson_defW`).
* **The big table, cut in two.** The box `2t × 2a × 2b × 2c` is the box `t × a × b × c` with every link cut in two
  (`fineBox`, a bijection carrying the steps of the doubled lattice to the box's shifts: `fineBox_step`), so its partition
  function is that of the doubled lattice (`fine_eq`).
* **`moved_eq`: the moved big table is the small table.** After bond moving, the big box with the weight `ω` has exactly the
  partition function of the small box with the weight `mkStep ω`; **`movedDef_eq`**: the same defect. In four dimensions, for
  every weight.
* **`big_le_small`**: before moving, the big box's partition function is at most the small box's (from `bondMove_le`).
* `loss ω t a b c = log Z_small − log Z_big ≥ 0` (`loss_nonneg`): the free energy bond moving gives up, the heat of the step.
  **`fine_defect`**: `1 − defB ω (2L₀) = e^{−(loss(2L₀) − 2 loss(L₀))} (1 − defB (mkStep ω) L₀)`, with `loss(T)` the loss of the
  box of period `T` and side `2L₀`. So **`sameTable_iff`**: the big table and the small table have the same defect exactly
  when the heat of the step is additive in the period, `loss(2L₀) = 2 loss(L₀)`; **`purer_iff`**: the big table is no more
  impure than the small one exactly when `loss(2L₀) ≤ 2 loss(L₀)`. Heat that is extensive in time cancels from the defect.
* **The flat end, proved.** `defB_le_of_near`: a weight within the factor `1 − ε` of the constant has `defB ω L₀ ≤ 6(2L₀)⁴ ε`;
  at the box `L₀ = 2` and `ε = e₀` that is `1536/131072 < 1/80`.
* **`smallBox_of_purer`**, **`uniformGap_of_purer`**: if the flow from Wilson's weight at `β` is within `e₀` of the constant
  after `K` steps (`exists_entry`: some `K` always is, by `mk_reaches`), and at each of those `K` steps the big table is no more
  impure than the small one at the boxes of the chain, then the box of side `2^{K+1}` of Wilson's theory has defect `< 1/80`
  (`condenses_at_entry`), `SmallBox 2 β` holds, and the 4D lattice has the uniform gap at `β`.

**What ym_gap had, under other names** (read after this file was written). `YangMills.CompressionDoor.CompressionAt g R`
(`P_β(2n) ≤ P_{Rβ}(n)`, open) is `Purer` for a map `R` of couplings, and `compression_iterate` is `chain`.
`YangMills.BondMoving.D_add_vol` (a doubling defect does not see a free energy per site) is the direction of `sameTable_iff`
in which additive heat cancels. `D_le_of_sandwich`, `D_sandwich_sharp`, `wilson_slack`: two-sided bond-moving bounds leave a
slack equal to the volume, so `Purer` needs the free energies lost per site on the boxes `n⁴` and `n³ × 2n` to agree to
`O(n⁻⁴)`, which is the gap itself (ym_gap's reading of the gap Ito and Seiler found in Tomboulis's 2007 interpolation). New
here: the Migdal–Kadanoff weight itself in place of a coupling map, so that moving gives equality (`moved_eq`), and the
descent proved at each `β` (`exists_entry`, `defB_le_of_near`), where ym_gap's `DescentAt` asks for it uniformly in the
physical scale and is open.

**Against `OneStepAbove`.** `OneStepAbove β₀` compares spectral ratios of transfer operators at every large side, with losses
`1 − η` whose product is bounded below uniformly in `β`, and gives the gap for all `β ≥ β₀` at once. The hypothesis here is,
for one `β`, `K` inequalities, each between four explicit finite-dimensional integrals (two box partition functions of the fine
lattice and two of the coarse one) at boxes fixed by `K`; the constant is `1`, nothing is uniform in `β`, and the end of the
chain is proved, not assumed. Neither implies the other in Lean. Asked at every step, past the entry, `OneStepAbove` is false
where Wilson's theory has a finite mass (`not_oneStepAll_of_finiteMass`); the chain here stops at the entry by construction.

**The temperature.** The box of period `L₀` is the lattice at the temperature `1/L₀`. The theorem gives the condensate at the
temperature `1/2^{K+1}`, `K` the number of blocking steps the flow takes to reach the flat region: the crossover from the
ultraviolet, where the weight is far from constant, to the infrared, where it is flat. A box hotter than that is not covered,
and a box of fixed side fails at weak coupling (`RH.YmChainJoins.fixed_box_fails`). That the crossover is the threshold below
which the box carries mass, and above which it is heat, is Tom's reading; the Lean gives the one direction above.

**Test for triviality.** `fine_defect` is algebra with logarithms: `purer_iff` restates the inequality of defects as an
inequality of losses; it adds no content, it says what the content is. `moved_eq` is `decimation` read on the box; the new work
is the bijection `fineBox`. `defB_le_of_near` and the chain are short. All the content about the 4D lattice at weak coupling is
in the hypothesis `Purer` at the `K` steps, which is not proved here. In two dimensions the big and the small table are the same
with no moving (`RH.BoxPurity.purityStep2D`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SameTable

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.OneBox RH.WeakCoupling RH.TransferOperator

/-! ## The box with any weight -/

/-- The partition function of the periodic box `t × a × b × c` with the weight `ω` on every plaquette. -/
def boxW (ω : PlaqWeight 2) (t a b c : ℕ) : ℝ := partW ω (boxSh t a b c) fun _ _ => 1

theorem boxW_pos (ω : PlaqWeight 2) (t a b c : ℕ) : 0 < boxW ω t a b c := by
  unfold boxW partW
  exact (continuous_prodW ω _ _).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun U => (prodW_pos ω _ _ U).le) (x := 1) (prodW_pos ω _ _ 1).ne'

theorem boxW_wilson {β : ℝ} (hβ : 0 ≤ β) (t a b c : ℕ) : boxW (wilson 2 hβ) t a b c = boxZ 2 β t a b c :=
  partW_one_wilson _ hβ

/-- **The box defect with the weight `ω`.** -/
def defB (ω : PlaqWeight 2) (L₀ : ℕ) : ℝ :=
  1 - boxW ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxW ω L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2

theorem defB_wilson {β : ℝ} (hβ : 0 ≤ β) (L₀ : ℕ) : defB (wilson 2 hβ) L₀ = boxDefect 2 β L₀ := by
  unfold defB boxDefect
  rw [boxW_wilson, boxW_wilson]

theorem defB_wilson_defW {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : defB (wilson 2 hβ) (n + 1) = RH.BoxPurity.defW (wilson 2 hβ) n := by
  rw [defB_wilson, RH.BoxPurity.defW_wilson]

/-! ## The big box is the small box with every link cut in two -/

/-- The shifts of the box as permutations. -/
def boxPerm (t a b c : ℕ) : Fin 4 → Equiv.Perm (Fin t × Fin a × Fin b × Fin c) :=
  ![(finRotate t).prodCongr (Equiv.refl _),
    (Equiv.refl _).prodCongr ((finRotate a).prodCongr (Equiv.refl _)),
    (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr ((finRotate b).prodCongr (Equiv.refl _))),
    (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (finRotate c)))]

theorem boxPerm_apply (t a b c : ℕ) (μ : Fin 4) (x : Fin t × Fin a × Fin b × Fin c) :
    boxPerm t a b c μ x = boxSh t a b c μ x := by
  fin_cases μ <;> rfl

theorem boxPerm_comm (t a b c : ℕ) (μ ν : Fin 4) (y : Fin t × Fin a × Fin b × Fin c) :
    boxPerm t a b c μ (boxPerm t a b c ν y) = boxPerm t a b c ν (boxPerm t a b c μ y) := by
  fin_cases μ <;> fin_cases ν <;> rfl

theorem rot_eq_add (n : ℕ) [NeZero n] (z : Fin n) : finRotate n z = z + 1 := finRotate_apply z

section fine

variable (t a b c : ℕ) [NeZero t] [NeZero (2 * t)] [NeZero a] [NeZero (2 * a)] [NeZero b] [NeZero (2 * b)] [NeZero c]
  [NeZero (2 * c)]

theorem coord_true (m : ℕ) [NeZero m] [NeZero (2 * m)] (y : Fin m) :
    RH.FixedBox.fineE2 m (y + 1, false) = RH.FixedBox.fineE2 m (y, true) + 1 :=
  RH.FixedBox.fine2_step m (y, true)

theorem coord_false (m : ℕ) [NeZero m] [NeZero (2 * m)] (y : Fin m) :
    RH.FixedBox.fineE2 m (y, true) = RH.FixedBox.fineE2 m (y, false) + 1 :=
  RH.FixedBox.fine2_step m (y, false)

/-- A site of the small box and a corner of the cube of side two, as a site of the big box. -/
def fineBox (x : Dbl (Fin t × Fin a × Fin b × Fin c)) : Fin (2 * t) × Fin (2 * a) × Fin (2 * b) × Fin (2 * c) :=
  (RH.FixedBox.fineE2 t (x.1.1, x.2 0), RH.FixedBox.fineE2 a (x.1.2.1, x.2 1), RH.FixedBox.fineE2 b (x.1.2.2.1, x.2 2),
    RH.FixedBox.fineE2 c (x.1.2.2.2, x.2 3))

theorem fineBox_step (μ : Fin 4) (x : Dbl (Fin t × Fin a × Fin b × Fin c)) :
    fineBox t a b c (dstep (boxPerm t a b c) μ x) = boxSh (2 * t) (2 * a) (2 * b) (2 * c) μ (fineBox t a b c x) := by
  rw [← boxPerm_apply]
  obtain ⟨⟨y0, y1, y2, y3⟩, ε⟩ := x
  fin_cases μ
  · cases h : ε 0 <;> simp [fineBox, dstep, boxPerm, h, coord_true, coord_false]
  · cases h : ε 1 <;> simp [fineBox, dstep, boxPerm, h, coord_true, coord_false]
  · cases h : ε 2 <;> simp [fineBox, dstep, boxPerm, h, coord_true, coord_false]
  · cases h : ε 3 <;> simp [fineBox, dstep, boxPerm, h, coord_true, coord_false]

theorem fineBox_bij : Function.Bijective (fineBox t a b c) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x x' h => ?_, ?_⟩
  · obtain ⟨⟨y0, y1, y2, y3⟩, ε⟩ := x
    obtain ⟨⟨z0, z1, z2, z3⟩, ε'⟩ := x'
    simp only [fineBox, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have e0 := (RH.FixedBox.fineE2 t).injective h0
    have e1 := (RH.FixedBox.fineE2 a).injective h1
    have e2 := (RH.FixedBox.fineE2 b).injective h2
    have e3 := (RH.FixedBox.fineE2 c).injective h3
    simp only [Prod.mk.injEq] at e0 e1 e2 e3
    refine Prod.ext (by simp [e0.1, e1.1, e2.1, e3.1]) (funext fun i => ?_)
    fin_cases i
    · exact e0.2
    · exact e1.2
    · exact e2.2
    · exact e3.2
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ]
    ring

/-- **The big box is the doubled lattice of the small one.** -/
theorem fine_eq (ω : PlaqWeight 2) :
    partW ω (dstep (boxPerm t a b c)) (fun _ _ => 1) = boxW ω (2 * t) (2 * a) (2 * b) (2 * c) :=
  partW_relabel ω _ _ (Equiv.ofBijective _ (fineBox_bij t a b c)) fun μ x => fineBox_step t a b c μ x

end fine

/-- **The moved big table is the small table**: after bond moving, the doubled box with the weight `ω` has the partition function
of the small box with the weight `mkStep ω`, exactly. -/
theorem moved_eq (ω : PlaqWeight 2) (t a b c : ℕ) :
    partW ω (dstep (boxPerm t a b c)) move = boxW (mkStep ω) t a b c := by
  rw [decimation]
  unfold boxW
  congr 1
  funext μ x
  exact boxPerm_apply t a b c μ x

/-- **Before moving, the big table's partition function is at most the small table's.** -/
theorem big_le_small (ω : PlaqWeight 2) (t a b c : ℕ) [NeZero t] [NeZero (2 * t)] [NeZero a] [NeZero (2 * a)] [NeZero b]
    [NeZero (2 * b)] [NeZero c] [NeZero (2 * c)] :
    boxW ω (2 * t) (2 * a) (2 * b) (2 * c) ≤ boxW (mkStep ω) t a b c := by
  rw [← fine_eq, ← moved_eq]
  exact bondMove_le _ ω (boxPerm_comm t a b c)

/-- The defect of the moved big table. -/
def movedDef (ω : PlaqWeight 2) (L₀ : ℕ) : ℝ :=
  1 - partW ω (dstep (boxPerm (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀))) move /
    partW ω (dstep (boxPerm L₀ (2 * L₀) (2 * L₀) (2 * L₀))) move ^ 2

/-- **The same table**: the moved big table has the defect of the small table with the blocked weight. -/
theorem movedDef_eq (ω : PlaqWeight 2) (L₀ : ℕ) : movedDef ω L₀ = defB (mkStep ω) L₀ := by
  unfold movedDef defB
  rw [moved_eq, moved_eq]

/-! ## The heat of the step -/

/-- **The free energy bond moving gives up**, on the box `t × a × b × c` of the small table: `log Z_small − log Z_big`. -/
def loss (ω : PlaqWeight 2) (t a b c : ℕ) : ℝ :=
  Real.log (boxW (mkStep ω) t a b c) - Real.log (boxW ω (2 * t) (2 * a) (2 * b) (2 * c))

theorem loss_nonneg (ω : PlaqWeight 2) (t a b c : ℕ) [NeZero t] [NeZero (2 * t)] [NeZero a] [NeZero (2 * a)] [NeZero b]
    [NeZero (2 * b)] [NeZero c] [NeZero (2 * c)] : 0 ≤ loss ω t a b c := by
  unfold loss
  exact sub_nonneg.2 (Real.log_le_log (boxW_pos _ _ _ _ _) (big_le_small ω t a b c))

theorem ratio_identity {A₂ A₁ B₂ B₁ : ℝ} (a2 : 0 < A₂) (a1 : 0 < A₁) (b2 : 0 < B₂) (b1 : 0 < B₁) :
    A₂ / A₁ ^ 2 = Real.exp (-((Real.log B₂ - Real.log A₂) - 2 * (Real.log B₁ - Real.log A₁))) * (B₂ / B₁ ^ 2) := by
  have l1 : Real.log (B₁ ^ 2) = 2 * Real.log B₁ := by rw [Real.log_pow]; norm_num
  have l2 : Real.log (A₁ ^ 2) = 2 * Real.log A₁ := by rw [Real.log_pow]; norm_num
  have e : -((Real.log B₂ - Real.log A₂) - 2 * (Real.log B₁ - Real.log A₁)) =
      Real.log (A₂ * B₁ ^ 2) - Real.log (B₂ * A₁ ^ 2) := by
    rw [Real.log_mul a2.ne' (by positivity), Real.log_mul b2.ne' (by positivity), l1, l2]; ring
  rw [e, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  field_simp

/-- **The fine defect is the coarse defect times the heat that is not additive in time.** -/
theorem fine_defect (ω : PlaqWeight 2) (L₀ : ℕ) :
    1 - defB ω (2 * L₀) = Real.exp (-(loss ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) - 2 * loss ω L₀ (2 * L₀) (2 * L₀) (2 * L₀))) *
      (1 - defB (mkStep ω) L₀) := by
  unfold defB loss
  rw [sub_sub_cancel, sub_sub_cancel]
  exact ratio_identity (boxW_pos _ _ _ _ _) (boxW_pos _ _ _ _ _) (boxW_pos _ _ _ _ _) (boxW_pos _ _ _ _ _)

/-- The big table is no more impure than the small table. -/
def Purer (ω : PlaqWeight 2) (L₀ : ℕ) : Prop := defB ω (2 * L₀) ≤ defB (mkStep ω) L₀

theorem one_sub_defB_pos (ω : PlaqWeight 2) (L₀ : ℕ) : 0 < 1 - defB ω L₀ := by
  unfold defB
  rw [sub_sub_cancel]
  exact div_pos (boxW_pos _ _ _ _ _) (pow_pos (boxW_pos _ _ _ _ _) 2)

/-- **The big table is no more impure than the small one exactly when the heat of the step is at most additive in time.** -/
theorem purer_iff (ω : PlaqWeight 2) (L₀ : ℕ) :
    Purer ω L₀ ↔ loss ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) ≤ 2 * loss ω L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
  have h := fine_defect ω L₀
  have hc := one_sub_defB_pos (mkStep ω) L₀
  unfold Purer
  constructor
  · intro hp
    have h1 : 1 - defB (mkStep ω) L₀ ≤ Real.exp (-(loss ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) -
        2 * loss ω L₀ (2 * L₀) (2 * L₀) (2 * L₀))) * (1 - defB (mkStep ω) L₀) := by rw [← h]; linarith
    have h2 : 1 ≤ Real.exp (-(loss ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) - 2 * loss ω L₀ (2 * L₀) (2 * L₀) (2 * L₀))) :=
      le_of_mul_le_mul_right (by linarith) hc
    have h3 := Real.one_le_exp_iff.1 h2
    linarith
  · intro hl
    have h2 : 1 ≤ Real.exp (-(loss ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) - 2 * loss ω L₀ (2 * L₀) (2 * L₀) (2 * L₀))) :=
      Real.one_le_exp_iff.2 (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 hc.le
    linarith

/-- **The big table and the small table have the same defect exactly when the heat of the step is additive in time.** -/
theorem sameTable_iff (ω : PlaqWeight 2) (L₀ : ℕ) :
    defB ω (2 * L₀) = defB (mkStep ω) L₀ ↔
      loss ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) = 2 * loss ω L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
  have h := fine_defect ω L₀
  have hc := one_sub_defB_pos (mkStep ω) L₀
  constructor
  · intro he
    have h2 : Real.exp (-(loss ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) - 2 * loss ω L₀ (2 * L₀) (2 * L₀) (2 * L₀))) = 1 := by
      have := h; rw [he] at this
      exact (mul_eq_right₀ hc.ne').1 this.symm
    have h3 := Real.exp_eq_one_iff _ |>.1 h2
    linarith
  · intro hl
    rw [show -(loss ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) - 2 * loss ω L₀ (2 * L₀) (2 * L₀) (2 * L₀)) = 0 by linarith,
      Real.exp_zero, one_mul] at h
    linarith

/-! ## The flat end -/

theorem card_plane : Fintype.card Plane = 6 := by decide

/-- **A weight near the constant has a nearly pure box.** -/
theorem partW_bounds {X : Type} [Fintype X] (ω : PlaqWeight 2) (sh : Fin 4 → X → X) {m : SUN 2} (hm : ∀ x, ω.w x ≤ ω.w m)
    {ε : ℝ} (h1 : ε ≤ 1) (hn : Near ε ω) :
    ((1 - ε) * ω.w m) ^ (Fintype.card X * 6) ≤ partW ω sh (fun _ _ => 1) ∧
      partW ω sh (fun _ _ => 1) ≤ ω.w m ^ (Fintype.card X * 6) := by
  have hM := ω.w_pos m
  have hlo : ∀ U, ((1 - ε) * ω.w m) ^ (Fintype.card X * 6) ≤ prodW ω sh (fun _ _ => 1) U := fun U => by
    unfold prodW
    calc ((1 - ε) * ω.w m) ^ (Fintype.card X * 6) = ∏ _x : X, ∏ _p : Plane, (1 - ε) * ω.w m := by
          rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ, card_plane, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => mul_nonneg (by linarith) hM.le)
          fun x _ => Finset.prod_le_prod (fun _ _ => mul_nonneg (by linarith) hM.le) fun p _ => by rw [pow_one]; exact hn _ _
  have hhi : ∀ U, prodW ω sh (fun _ _ => 1) U ≤ ω.w m ^ (Fintype.card X * 6) := fun U => by
    unfold prodW
    calc _ ≤ ∏ _x : X, ∏ _p : Plane, ω.w m :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => (pow_pos (ω.w_pos _) _).le)
            fun x _ => Finset.prod_le_prod (fun _ _ => (pow_pos (ω.w_pos _) _).le) fun p _ => by rw [pow_one]; exact hm _
      _ = _ := by rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ, card_plane, ← pow_mul, Nat.mul_comm]
  unfold partW
  constructor
  · have := integral_mono (μ := linkM X) (integrable_const _) (integrable_prodW ω sh _) hlo
    simpa using this
  · have := integral_mono (μ := linkM X) (integrable_prodW ω sh _) (integrable_const _) hhi
    simpa using this

theorem card_box (L₀ : ℕ) : Fintype.card (Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀)) * 6 =
    2 * (Fintype.card (Fin L₀ × Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀)) * 6) := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- **The flat end**: `defB ω L₀ ≤ 6 (2L₀)⁴ ε` for a weight within the factor `1 − ε` of the constant. -/
theorem defB_le_of_near (ω : PlaqWeight 2) {ε : ℝ} (h1 : ε ≤ 1) (hn : Near ε ω) (L₀ : ℕ) :
    defB ω L₀ ≤ ((2 * L₀) ^ 4 * 6 : ℕ) * ε := by
  obtain ⟨m, hm⟩ := exists_max ω
  have hM := ω.w_pos m
  set n₂ := Fintype.card (Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀)) * 6 with hn₂
  set n₁ := Fintype.card (Fin L₀ × Fin (2 * L₀) × Fin (2 * L₀) × Fin (2 * L₀)) * 6 with hn₁
  have hnn : n₂ = 2 * n₁ := card_box L₀
  have hc : n₂ = (2 * L₀) ^ 4 * 6 := by rw [hn₂]; simp only [Fintype.card_prod, Fintype.card_fin]; ring
  obtain ⟨lo2, -⟩ := partW_bounds ω (boxSh (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀)) hm h1 hn
  obtain ⟨-, hi1⟩ := partW_bounds ω (boxSh L₀ (2 * L₀) (2 * L₀) (2 * L₀)) hm h1 hn
  have z1 := boxW_pos ω L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  change ((1 - ε) * ω.w m) ^ n₂ ≤ boxW ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) at lo2
  change boxW ω L₀ (2 * L₀) (2 * L₀) (2 * L₀) ≤ ω.w m ^ n₁ at hi1
  have key : (1 - ε) ^ n₂ ≤ boxW ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxW ω L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 := by
    rw [le_div_iff₀ (pow_pos z1 2)]
    calc (1 - ε) ^ n₂ * boxW ω L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 ≤ (1 - ε) ^ n₂ * (ω.w m ^ n₁) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z1.le hi1 2) (pow_nonneg (by linarith) _)
      _ = ((1 - ε) * ω.w m) ^ n₂ := by rw [mul_pow, ← pow_mul, hnn, mul_comm n₁ 2]
      _ ≤ _ := lo2
  have bern := one_add_mul_le_pow (a := -ε) (by linarith) n₂
  unfold defB
  rw [← hc]
  have : (1 : ℝ) + (n₂ : ℝ) * -ε = 1 - n₂ * ε := by ring
  rw [show (1 : ℝ) + -ε = 1 - ε by ring] at bern
  linarith

/-! ## The chain from Wilson's weight -/

/-- **The flow from Wilson's weight reaches the flat region** (from `mk_reaches`). -/
theorem exists_entry {β : ℝ} (hβ : 0 ≤ β) : ∃ K : ℕ, Near e₀ (mkIter K (wilson 2 hβ)) := by
  obtain ⟨k₀, hk⟩ := mk_reaches hβ (by unfold e₀; norm_num : 1 - e₀ < 1)
  exact ⟨k₀, hk k₀ le_rfl⟩

/-- **The chain**: `K` steps at which the big table is no more impure than the small one carry the defect of the end down to the
box `2^j · 2`. -/
theorem chain (ω₀ : PlaqWeight 2) (K : ℕ) (h : ∀ i < K, Purer (mkIter i ω₀) (2 ^ (K - 1 - i) * 2)) :
    ∀ j ≤ K, defB (mkIter (K - j) ω₀) (2 ^ j * 2) ≤ defB (mkIter K ω₀) 2 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hi := h (K - (j + 1)) (by omega)
    have e1 : K - 1 - (K - (j + 1)) = j := by omega
    have e2 : K - (j + 1) + 1 = K - j := by omega
    unfold Purer at hi
    rw [e1, ← mkIter_succ, e2] at hi
    calc defB (mkIter (K - (j + 1)) ω₀) (2 ^ (j + 1) * 2) = defB (mkIter (K - (j + 1)) ω₀) (2 * (2 ^ j * 2)) := by
          rw [pow_succ]; ring_nf
      _ ≤ defB (mkIter (K - j) ω₀) (2 ^ j * 2) := hi
      _ ≤ _ := ih (by omega)

/-- **The box of Wilson's theory at the temperature `1/2^{K+1}` condenses**, if the flow is flat after `K` steps and at each of
them the big table is no more impure than the small one. -/
theorem condenses_at_entry {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (hK : Near e₀ (mkIter K (wilson 2 hβ)))
    (h : ∀ i < K, Purer (mkIter i (wilson 2 hβ)) (2 ^ (K - 1 - i) * 2)) : boxDefect 2 β (2 ^ K * 2) < 1 / 80 := by
  have hc := chain (wilson 2 hβ) K h K le_rfl
  rw [Nat.sub_self, mkIter_zero, defB_wilson] at hc
  have hf := defB_le_of_near (mkIter K (wilson 2 hβ)) (by unfold e₀; norm_num) hK 2
  calc boxDefect 2 β (2 ^ K * 2) ≤ defB (mkIter K (wilson 2 hβ)) 2 := hc
    _ ≤ (((2 * 2) ^ 4 * 6 : ℕ) : ℝ) * e₀ := hf
    _ < 1 / 80 := by unfold e₀; norm_num

theorem smallBox_of_purer {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (hK : Near e₀ (mkIter K (wilson 2 hβ)))
    (h : ∀ i < K, Purer (mkIter i (wilson 2 hβ)) (2 ^ (K - 1 - i) * 2)) : SmallBox 2 β :=
  ⟨2 ^ K * 2, by have := Nat.one_le_two_pow (n := K); omega, condenses_at_entry hβ K hK h⟩

/-- **The uniform gap of the 4D lattice at `β`** from the `K` steps. -/
theorem uniformGap_of_purer {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (hK : Near e₀ (mkIter K (wilson 2 hβ)))
    (h : ∀ i < K, Purer (mkIter i (wilson 2 hβ)) (2 ^ (K - 1 - i) * 2)) : UniformGap 2 β :=
  uniformGap_of_smallBox hβ (smallBox_of_purer hβ K hK h)

/-- **In terms of heat**: the gap at `β` if at each of the `K` steps the heat of bond moving is at most additive in time. -/
theorem uniformGap_of_heat {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (hK : Near e₀ (mkIter K (wilson 2 hβ)))
    (h : ∀ i < K, loss (mkIter i (wilson 2 hβ)) (2 * (2 ^ (K - 1 - i) * 2)) (2 * (2 ^ (K - 1 - i) * 2))
        (2 * (2 ^ (K - 1 - i) * 2)) (2 * (2 ^ (K - 1 - i) * 2)) ≤
      2 * loss (mkIter i (wilson 2 hβ)) (2 ^ (K - 1 - i) * 2) (2 * (2 ^ (K - 1 - i) * 2)) (2 * (2 ^ (K - 1 - i) * 2))
        (2 * (2 ^ (K - 1 - i) * 2))) : UniformGap 2 β :=
  uniformGap_of_purer hβ K hK fun i hi => (purer_iff _ _).2 (h i hi)

end RH.SameTable

end

#print axioms RH.SameTable.defB_wilson
#print axioms RH.SameTable.fineBox_step
#print axioms RH.SameTable.fine_eq
#print axioms RH.SameTable.moved_eq
#print axioms RH.SameTable.big_le_small
#print axioms RH.SameTable.movedDef_eq
#print axioms RH.SameTable.fine_defect
#print axioms RH.SameTable.purer_iff
#print axioms RH.SameTable.sameTable_iff
#print axioms RH.SameTable.defB_le_of_near
#print axioms RH.SameTable.exists_entry
#print axioms RH.SameTable.condenses_at_entry
#print axioms RH.SameTable.smallBox_of_purer
#print axioms RH.SameTable.uniformGap_of_purer
#print axioms RH.SameTable.uniformGap_of_heat
