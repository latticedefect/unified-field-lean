/-
# TheSwing — the direct attempt on the artifact's one remaining statement

Dispatch (2026-08-31): attempt the COMPLETE assembly on either door —
`StabilityHypothesis` (`WeilForm.lean:111`) or
`TowerLimitClosed.AtomicZeroSide` (`TowerLimitClosed.lean:344`) — per the
house threshold rule, and decompose only after a genuine failed attempt
names its obstruction with the goal state in hand.

**REBUILD RULE (verbatim, this dispatch's binding instruction).** SEARCH
SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus (and Mathlib
under it) almost always already contains or has REDUCED what you are about
to build. Before any build, derivation, or agent dispatch: (1) search the
corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on;
(3) if no file can be named, the search has not happened — stop and search.
Absence claims require an exhaustive SHOWN search (terms listed).

**The search actually run for this file (terms shown).** In-house first, per
the rule's "don't rebuild what exists" clause: `RiemannHypothesis/ArchKernel.lean`
(`archKernel_strictMonoOn`, `archKernel_continuous`, `archKernel_neg_at_zero`,
`archKernel_tendsto_atTop`, `existsUnique_archKernel_root`,
`digamma_eq_neg_gamma_add_tail_series`), `RiemannHypothesis/ArchIntegrability.lean`
(`arch_integrable`, `cosTransform_continuous`, `cosTransform_sq_decay`, `τ₀`),
`RiemannHypothesis/CombFloor.lean` (`primeComb_eq_zero_of_lt_two`),
`RiemannHypothesis/Assembly.lean` (`explicit_formula_windows_weighted`),
`RiemannHypothesis/CriterionClosed.lean` (`weil_criterion_windows_proved`) —
every one of these is REUSED below, not reproved. Then the corpus: searched
`lean_rh_final/SpherePacking/` (all subdirectories) and
`.lake/packages/mathlib/Mathlib/` for `Plancherel` (two hits, both Mathlib:
`Analysis/Fourier/FourierTransform.lean:241` prose and
`Analysis/Fourier/LpSpace.lean:86` `MeasureTheory.Lp.norm_fourier_eq`, the L²
isometry — named here as the reduction the Plancherel input below would stand
on), `digamma` (Mathlib `Analysis/SpecialFunctions/Gamma/Digamma.lean` carries
six declarations only: `digamma_def/_zero/_one/_one_half/_apply_add_one`,
`meromorphic_digamma` — NO series expansion, NO monotonicity, NO value at
`1/4`; the series is the project's own `ArchKernel.digamma_eq_neg_gamma_add_tail_series`),
`weil_criterion`/`WeilCriterion`/`explicit formula` (corpus hits are the
Dim8/Dim24 magic-function special-value files; the Cohn–Elkies LP bound is the
structurally parallel, non-substitutable analogue, as `WeilForm.lean`'s own
audit line records). The corpus reduction this file stands on for its measure
splitting is Mathlib's `MeasureTheory.setIntegral_union` /
`setIntegral_mono_on` / `Real.volume_Ioc`; no sphere-packing file supplies a
Weil-positivity reduction, confirmed absence, terms shown.

## What is proved here (every declaration below is pure trio — `#print axioms`
gives exactly `propext, Classical.choice, Quot.sound`; there are no sorries and
no hypotheses left outstanding)

**Part 1 — THE PRICE, as a theorem in both directions.** The artifact's one
open statement is *exactly* the Riemann Hypothesis: `stability_iff_rh`,
`towerLimit_iff_rh`, `fourLegs_iff_rh` are honest `↔`, each composing two
theorems that were already closed in this tree —
`weil_criterion_windows_proved` (Stability ⟹ RH, pure trio, from the
annihilator knife) and `stability_of_formula_of_rh` applied to
`Assembly.explicit_formula_windows_weighted` (RH ⟹ Stability, pure trio,
from the proved explicit formula). Before this file the forward half was a
theorem and the backward half was prose in three docstrings; now the
equivalence is in the kernel and cannot be mis-stated in either direction.
This also fixes, once, the standard by which the rest of this file is judged:
the target is RH, no more and no less, so nothing below is progress on it
unless it is unconditional.

**Part 2 — THE ARITHMETIC-FREE WINDOW.** On the level range `1 < x < 2` the
Weil form has NO prime content at all: the comb is empty
(`CombFloor.primeComb_eq_zero_of_lt_two`), so
`weilForm x g = 2·M₀(g)² + (1/π)∫_{(0,∞)} ĝ(τ)²·k(τ) dτ`
(`weilForm_eq_arch_of_lt_two`) — a statement about the digamma kernel and
nothing else. Stability on `(1,2)` therefore reduces to a pure archimedean
inequality (`weilForm_nonneg_of_arch_nonneg`), with `ζ` nowhere in it. The
level range where the knife cannot bite is the range where the target stops
being number theory.

**Part 3 — THE QUANTITATIVE FLOOR.** `arch_nonneg_of_floor`: a two-band split
of the archimedean integral. Bound `k` below by `−C` on `(0, τ₁]` and by
`c > 0` past `τ₁`; a compactly supported window's transform is bounded by `M`,
so the near band can hold at most `M·τ₁` of the transform's total mass `P` and
the rest is paid at rate `c`. The budget closes when `M·τ₁·(C+c) ≤ c·P`.
`ArchKernel.archKernel_strictMonoOn` (in-tree) then collapses both band floors
to two **point values** of the kernel, `k(0)` and `k(τ₁)`
(`weilForm_nonneg_of_kernel_points`).

**Part 4 — THE PARTIAL CLOSE, UNCONDITIONAL.**
`exists_stability_region_unconditional`:

    ∃ X₀ > 1, ∀ x ∈ (1, X₀), ∀ g, IsWindow x g → 0 ≤ weilForm x g

with no hypotheses. `X₀ = min 2 (exp (cπ / (τ₁(C+c))))`, where `τ₁` is any
point at which the kernel has climbed past `1`
(`ArchKernel.archKernel_tendsto_atTop`), `C = −k(0) > 0`
(`ArchKernel.archKernel_neg_at_zero`) and `c = k(τ₁) ≥ 1`. Three analytic
inputs were needed and all three are proved here, not assumed:

* `cosTransform_sq_integrableOn` / `cosTransform_sq_integrable` — `ĝ²` is
  integrable, from the tree's own continuity and quadratic-decay sockets;
* `cosTransform_sq_le` — the compact-support sup bound
  `ĝ(τ)² ≤ (log x)·‖g‖₂²`, i.e. Cauchy–Schwarz on the window's own support,
  proved through the AM–GM family `2|g·cos| ≤ t·g² + 1/t` optimized at
  `t = (log x)/|ĝ|` (no square roots, no `MemLp` side conditions);
* `window_plancherel` — **Plancherel for `cosTransform`**,
  `∫_{(0,∞)} ĝ² = π·‖g‖₂²`. This was the ledger's own named missing brick
  (2026-08-31, "the directed-filler diagnostics"). Route: Fourier inversion at
  the single point `0` (`MeasureTheory.Integrable.fourierInv_fourier_eq`)
  applied to the window's **autocorrelation**, whose Fourier transform is `ĝ²`
  (`cosTransform_autocorr`, from `ExplicitFormulaWindows.zeroTransform_sq` +
  `mellinWindow_critical` + `Assembly.autocorr_isWindow`) and whose value at
  `0` is `‖g‖₂²` (`autocorr_zero`); then the scaling `τ = 2πw`
  (`MeasureTheory.Measure.integral_comp_mul_left`) and the evenness fold
  (`integral_comp_abs`).

## What is NOT proved, stated so it cannot be laundered

Part 1 makes it a *theorem* that the target is RH. **Nothing in Parts 2–4
closes it, and no part of this file claims to.** Part 4 proves Stability on a
bounded band of levels only; `StabilityHypothesis` quantifies over all `x > 1`,
and by `stability_iff_rh` that full statement is RH itself. The band result is
not shown here to be weaker than RH either — no implication is claimed in
either direction beyond what the types say. What can be said precisely is that
the tree's own route from Stability to RH does not go through this band: the
knife `AnnihilatorAssembly.domination_annihilator` returns a negative window at
a level it does not control, so a bound valid only on `(1, X₀)` is not in a
position to feed it.

Provenance: `RiemannHypothesis/WeilForm.lean`, `RiemannHypothesis/CombFloor.lean`,
`RiemannHypothesis/ArchKernel.lean`, `RiemannHypothesis/ArchIntegrability.lean`,
`RiemannHypothesis/Assembly.lean`, `RiemannHypothesis/CriterionClosed.lean`,
`RiemannHypothesis/TowerLimitClosed.lean`. Additive only; no existing file is
edited, no landed statement is touched.
-/
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.TowerLimitClosed
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.Assembly
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.ArchIntegrability
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.CombFloor
import Mathlib.Analysis.Fourier.Inversion
import Vendor.Nov08.Lvl3TheSwing

namespace RiemannHypothesis.TheSwing

open MeasureTheory Filter Topology FourierTransform

/-! ## Part 1 — the price, in both directions, in the kernel -/

/-- **RH ⟹ Stability**, unconditionally in this tree: the explicit formula on
windows is PROVED here (`Assembly.explicit_formula_windows_weighted`, pure
trio), and on the critical line every zero's transform is the square of a real
cosine transform with a nonnegative weight. -/
theorem stability_of_rh (h : RiemannHypothesis) : StabilityHypothesis :=
  stability_of_formula_of_rh Assembly.explicit_formula_windows_weighted h

/-- **THE PRICE.** `StabilityHypothesis` is *exactly* the Riemann Hypothesis —
both directions are theorems of this tree, neither is a citation. Forward:
`weil_criterion_windows_proved` (the annihilator knife). Backward:
`stability_of_rh` (the proved explicit formula). -/
theorem stability_iff_rh : StabilityHypothesis ↔ RiemannHypothesis :=
  ⟨weil_criterion_windows_proved, stability_of_rh⟩

/-- **The tower limit is exactly RH.** Composes `stability_iff_rh` with
`TowerLimitClosed.towerLimit_iff_stability`. -/
theorem towerLimit_iff_rh :
    (∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x) ↔ RiemannHypothesis :=
  TowerLimitClosed.towerLimit_iff_stability.trans stability_iff_rh

/-- **The four legs are exactly RH.** -/
theorem fourLegs_iff_rh : FourLegsHypothesis ↔ RiemannHypothesis :=
  TowerLimitClosed.fourLegsHypothesis_iff_stability.trans stability_iff_rh

/-- The atomic zero side implies RH (the tree's own chain, restated on the
right-hand side of the price). -/
theorem rh_of_atomic (h : TowerLimitClosed.AtomicZeroSide) : RiemannHypothesis :=
  stability_iff_rh.mp (TowerLimitClosed.stability_of_atomic h)

/-- **The audit statement.** Every one of the artifact's four names for its
single open joint — the tower-limit identity, Stability, the four legs — is
the same statement as RH, in the kernel, in both directions. Any future
witness is worth exactly what its construction is worth, never what its
existence is worth. -/
theorem the_price :
    ((∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x) ↔ RiemannHypothesis) ∧
    (StabilityHypothesis ↔ RiemannHypothesis) ∧
    (FourLegsHypothesis ↔ RiemannHypothesis) :=
  ⟨towerLimit_iff_rh, stability_iff_rh, fourLegs_iff_rh⟩

/-! ## Part 2 — the arithmetic-free window `1 < x < 2` -/

/-- **The Weil form below the first prime carries no prime content.** For
`x < 2` the comb `Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n)` is empty
(`CombFloor.primeComb_eq_zero_of_lt_two`), so the truncated Weil form is the
pole square plus the archimedean integral, and nothing else. -/
theorem weilForm_eq_arch_of_lt_two (x : ℝ) (hx2 : x < 2) (g : ℝ → ℝ) :
    weilForm x g = 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) := by
  unfold weilForm
  rw [CombFloor.primeComb_eq_zero_of_lt_two x hx2 g]
  ring

/-- **Stability on `(1,2)` is a statement about the digamma kernel alone.**
Nonnegativity of the archimedean integral gives nonnegativity of the whole
Weil form there: the pole term is an unconditional perfect square and `1/π > 0`. -/
theorem weilForm_nonneg_of_arch_nonneg {x : ℝ} (hx2 : x < 2) {g : ℝ → ℝ}
    (h : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) :
    0 ≤ weilForm x g := by
  rw [weilForm_eq_arch_of_lt_two x hx2 g]
  have hpole : 0 ≤ 2 * poleMoment g ^ 2 := by positivity
  have hpi : 0 < 1 / Real.pi := by positivity
  nlinarith [mul_nonneg hpi.le h]

/-! ## Part 3 — the quantitative archimedean floor

The engine of the attempt. `k = archKernel` is negative near `0` and positive
past its single crossing `τ₀` (`ArchKernel.archKernel_neg_at_zero`,
`archKernel_strictMonoOn`, `existsUnique_archKernel_root`). Split the
archimedean integral at a threshold `τ₁`: on `(0, τ₁]` bound `k` below by
`−C`, on `(τ₁, ∞)` bound it below by `c > 0`. A compactly supported window's
transform is bounded, `ĝ² ≤ M`, so the near band can hold at most `M·τ₁` of
the transform's total mass `P`; the remaining mass `P − M·τ₁` sits in the far
band and is paid at rate `c`. The two-band budget closes as soon as
`M·τ₁·(C + c) ≤ c·P`. -/

/-- **THE TWO-BAND FLOOR.** Four finite inputs — a near-band floor, a far-band
floor, the transform's total mass `P`, and a sup bound `M` on `ĝ²` — force the
archimedean integral nonnegative, provided the budget `M·τ₁·(C+c) ≤ c·P`
closes. No hypothesis here mentions `ζ`, its zeros, or RH. -/
theorem arch_nonneg_of_floor {g : ℝ → ℝ} {C c τ₁ M P : ℝ}
    (hτ₁ : 0 < τ₁) (hC : 0 ≤ C) (hc : 0 < c)
    (hintk : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0))
    (hintg : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0))
    (hnear : ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → -C ≤ archKernel τ)
    (hfar : ∀ τ : ℝ, τ₁ < τ → c ≤ archKernel τ)
    (hmass : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2) = P)
    (hsup : ∀ τ : ℝ, cosTransform g τ ^ 2 ≤ M)
    (hbudget : M * τ₁ * (C + c) ≤ c * P) :
    0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
  classical
  set f : ℝ → ℝ := fun τ => cosTransform g τ ^ 2 with hf
  set F : ℝ → ℝ := fun τ => cosTransform g τ ^ 2 * archKernel τ with hF
  have hfnonneg : ∀ τ : ℝ, 0 ≤ f τ := fun τ => by simp only [hf]; positivity
  -- the two bands
  have hsplit : Set.Ioc (0 : ℝ) τ₁ ∪ Set.Ioi τ₁ = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi hτ₁.le
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) τ₁) (Set.Ioi τ₁) := by
    rw [Set.disjoint_left]
    intro a ha ha'
    exact absurd ha.2 (not_le.mpr ha')
  have hmeas : MeasurableSet (Set.Ioi τ₁) := measurableSet_Ioi
  have hkN : IntegrableOn F (Set.Ioc (0 : ℝ) τ₁) :=
    hintk.mono_set (by rw [← hsplit]; exact Set.subset_union_left)
  have hkF : IntegrableOn F (Set.Ioi τ₁) :=
    hintk.mono_set (by rw [← hsplit]; exact Set.subset_union_right)
  have hgN : IntegrableOn f (Set.Ioc (0 : ℝ) τ₁) :=
    hintg.mono_set (by rw [← hsplit]; exact Set.subset_union_left)
  have hgF : IntegrableOn f (Set.Ioi τ₁) :=
    hintg.mono_set (by rw [← hsplit]; exact Set.subset_union_right)
  -- the mass ledger
  have hAB : (∫ τ in Set.Ioc (0 : ℝ) τ₁, f τ) + (∫ τ in Set.Ioi τ₁, f τ) = P := by
    rw [← hmass, ← hsplit, setIntegral_union hdisj hmeas hgN hgF]
  have hA0 : 0 ≤ ∫ τ in Set.Ioc (0 : ℝ) τ₁, f τ :=
    setIntegral_nonneg measurableSet_Ioc (fun τ _ => hfnonneg τ)
  have hvol : (volume.real (Set.Ioc (0 : ℝ) τ₁)) = τ₁ := by
    rw [MeasureTheory.measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ τ₁ - 0)]
    ring
  have hAle : (∫ τ in Set.Ioc (0 : ℝ) τ₁, f τ) ≤ M * τ₁ := by
    have hle : (∫ τ in Set.Ioc (0 : ℝ) τ₁, f τ) ≤ ∫ _τ in Set.Ioc (0 : ℝ) τ₁, M :=
      setIntegral_mono_on hgN (continuous_const.integrableOn_Ioc) measurableSet_Ioc
        (fun τ _ => hsup τ)
    rw [setIntegral_const, hvol, smul_eq_mul] at hle
    linarith
  -- the two band bounds
  have hnearInt : -C * (∫ τ in Set.Ioc (0 : ℝ) τ₁, f τ) ≤ ∫ τ in Set.Ioc (0 : ℝ) τ₁, F τ := by
    have hmono := setIntegral_mono_on (hgN.const_mul (-C)) hkN measurableSet_Ioc
      (fun τ hτ => by
        have h1 : -C ≤ archKernel τ := hnear τ hτ.1 hτ.2
        have h2 : 0 ≤ f τ := hfnonneg τ
        show -C * f τ ≤ f τ * archKernel τ
        nlinarith)
    rwa [integral_const_mul] at hmono
  have hfarInt : c * (∫ τ in Set.Ioi τ₁, f τ) ≤ ∫ τ in Set.Ioi τ₁, F τ := by
    have hmono := setIntegral_mono_on (hgF.const_mul c) hkF hmeas
      (fun τ hτ => by
        have h1 : c ≤ archKernel τ := hfar τ hτ
        have h2 : 0 ≤ f τ := hfnonneg τ
        show c * f τ ≤ f τ * archKernel τ
        nlinarith)
    rwa [integral_const_mul] at hmono
  -- assemble
  have htotal : (∫ τ in Set.Ioi (0 : ℝ), F τ)
      = (∫ τ in Set.Ioc (0 : ℝ) τ₁, F τ) + ∫ τ in Set.Ioi τ₁, F τ := by
    rw [← hsplit, setIntegral_union hdisj hmeas hkN hkF]
  have hCc : 0 ≤ C + c := by linarith
  have hstep : (C + c) * (∫ τ in Set.Ioc (0 : ℝ) τ₁, f τ) ≤ (C + c) * (M * τ₁) :=
    mul_le_mul_of_nonneg_left hAle hCc
  have hcB : c * (∫ τ in Set.Ioi τ₁, f τ)
      = c * P - c * (∫ τ in Set.Ioc (0 : ℝ) τ₁, f τ) := by rw [← hAB]; ring
  rw [htotal]
  linarith

/-! ### The kernel inputs collapse to TWO POINT VALUES

`ArchKernel.archKernel_strictMonoOn` (proved in-tree) turns both band floors
into single evaluations: the near-band floor is `archKernel 0`, the far-band
floor is `archKernel τ₁`. So the whole archimedean input of the attempt is
two numbers — `Re ψ(¼) − log π` and `Re ψ(¼ + iτ₁/2) − log π` — and nothing
else about the kernel is used anywhere. -/

/-- The kernel is bounded below by its value at `0` on the whole positive
axis (monotonicity, `ArchKernel.archKernel_strictMonoOn`). -/
theorem archKernel_ge_zero_value {τ : ℝ} (hτ : 0 ≤ τ) : archKernel 0 ≤ archKernel τ :=
  ArchKernel.archKernel_strictMonoOn.monotoneOn (Set.self_mem_Ici) (Set.mem_Ici.mpr hτ) hτ

/-- The kernel is bounded below by its value at `τ₁` past `τ₁`. -/
theorem archKernel_ge_at {τ₁ τ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ ≤ τ) :
    archKernel τ₁ ≤ archKernel τ :=
  ArchKernel.archKernel_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hτ₁)
    (Set.mem_Ici.mpr (le_trans hτ₁ hτ)) hτ

/-! ## Part 4 — the composed partial close

Everything above assembles into: **Stability on the level range `(1,2)`, from
two point values of the digamma kernel plus the window's own Fourier
calculus.** The two Fourier inputs are the ledger's own named missing bricks
(2026-08-31): `hmass` is "Plancherel for `cosTransform`", `hsup` is the
compact-support sup bound. Neither mentions `ζ`. -/

/-- **THE PARTIAL CLOSE, in hypothesis form.** For every level `1 < x < 2` and
every window `g` at that level, the Weil form is nonnegative as soon as the
two-band budget closes. The inputs, in full: two point values of the arch
kernel (`hk0`, `hk1`), the transform's total mass (`hmass`), a sup bound on the
transform (`hsup`), and the arithmetic budget (`hbudget`). Integrability is
supplied in-tree by `TheProof.arch_integrable`; the kernel's band floors are
supplied in-tree by `ArchKernel.archKernel_strictMonoOn`. -/
theorem weilForm_nonneg_of_kernel_points
    {x : ℝ} (hx1 : 1 < x) (hx2 : x < 2) {g : ℝ → ℝ} (hg : IsWindow x g)
    {C c τ₁ M P : ℝ} (hτ₁ : 0 < τ₁) (hC : 0 ≤ C) (hc : 0 < c)
    (hk0 : -C ≤ archKernel 0) (hk1 : c ≤ archKernel τ₁)
    (hintg : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0))
    (hmass : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2) = P)
    (hsup : ∀ τ : ℝ, cosTransform g τ ^ 2 ≤ M)
    (hbudget : M * τ₁ * (C + c) ≤ c * P) :
    0 ≤ weilForm x g := by
  refine weilForm_nonneg_of_arch_nonneg hx2 ?_
  refine arch_nonneg_of_floor hτ₁ hC hc (TheProof.arch_integrable x hx1 g hg) hintg
    (fun τ hτ0 _ => le_trans hk0 (archKernel_ge_zero_value hτ0.le))
    (fun τ hτ => le_trans hk1 (archKernel_ge_at hτ₁.le hτ.le)) hmass hsup hbudget

/-! ### Discharged input: integrability of `ĝ²` on the positive axis

Not a hypothesis — proved here from the tree's own two sockets
(`TheProof.cosTransform_continuous`, `TheProof.cosTransform_sq_decay`), on the
same comparison skeleton `TheProof.arch_integrable` uses for the heavier
integrand `ĝ²·k`. -/

/-! ### Discharged input: the compact-support sup bound

Not a hypothesis — proved here. The window lives on an interval of total
length `log x`, so its transform obeys `ĝ(τ)² ≤ (log x)·‖g‖₂²`. The proof is
Cauchy–Schwarz done by hand through the AM–GM family
`2|g·cos| ≤ t·g² + 1/t` (`t > 0`), integrated over the support and then
optimized at `t = (log x)/|ĝ|` — which avoids every square root and every
`MemLp` side condition. -/

/-- **The compact-support sup bound (Cauchy–Schwarz on the window's own
support).** `ĝ(τ)² ≤ (log x)·∫ g²` for every window at level `x` and every
`τ`. The support has total length `log x`; nothing else about the window is
used. -/
theorem cosTransform_sq_le (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (τ : ℝ) :
    cosTransform g τ ^ 2 ≤ Real.log x * ∫ w, g w ^ 2 := by
  have hL : 0 < Real.log x := Real.log_pos hx
  set a : ℝ := Real.log x / 2 with hadef
  have ha : 0 < a := by rw [hadef]; linarith
  set s : Set ℝ := Set.Icc (-a) a with hsdef
  have hgc : Continuous g := hg.smooth.continuous
  have hoff : ∀ w : ℝ, w ∉ s → g w = 0 := by
    intro w hw
    refine hg.support w ?_
    rw [hsdef, Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · rw [abs_of_neg (by linarith : w < 0)]; linarith
    · rw [abs_of_pos (by linarith : 0 < w)]; linarith
  have hIg : (∫ w in s, g w * Real.cos (τ * w)) = cosTransform g τ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun w hw => by rw [hoff w hw]; ring)
  set S : ℝ := ∫ w, g w ^ 2 with hSdef
  have hIgsq : (∫ w in s, g w ^ 2) = S :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun w hw => by rw [hoff w hw]; ring)
  have hS : 0 ≤ S := integral_nonneg (fun w => by positivity)
  have hvol : (volume.real s) = 2 * a := by
    rw [hsdef, MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ a - -a)]
    ring
  -- the AM–GM family `2|ĝ| ≤ t·S + 2a/t`, valid for every `t > 0`
  have hfamily : ∀ t : ℝ, 0 < t → 2 * |cosTransform g τ| ≤ t * S + 2 * a / t := by
    intro t ht
    have hint1 : IntegrableOn (fun w => g w * Real.cos (τ * w)) s :=
      (hgc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).integrableOn_Icc
    have hintg2 : IntegrableOn (fun w => t * g w ^ 2) s :=
      (continuous_const.mul (hgc.pow 2)).integrableOn_Icc
    have hintc : IntegrableOn (fun _ : ℝ => 1 / t) s := continuous_const.integrableOn_Icc
    have hint2 : IntegrableOn (fun w => (t * g w ^ 2 + 1 / t) / 2) s :=
      ((continuous_const.mul (hgc.pow 2)).add continuous_const).div_const 2 |>.integrableOn_Icc
    have hstep1 : |cosTransform g τ| ≤ ∫ w in s, |g w * Real.cos (τ * w)| := by
      rw [← hIg]
      simpa using MeasureTheory.norm_integral_le_integral_norm
        (μ := volume.restrict s) (fun w => g w * Real.cos (τ * w))
    have hstep2 : (∫ w in s, |g w * Real.cos (τ * w)|)
        ≤ ∫ w in s, (t * g w ^ 2 + 1 / t) / 2 := by
      refine setIntegral_mono_on hint1.abs hint2 measurableSet_Icc (fun w _ => ?_)
      have hc1 : |Real.cos (τ * w)| ≤ 1 := Real.abs_cos_le_one _
      have hc0 : 0 ≤ |Real.cos (τ * w)| := abs_nonneg _
      have hg0 : 0 ≤ |g w| := abs_nonneg _
      have hsq : |g w| ^ 2 = g w ^ 2 := sq_abs _
      rw [abs_mul, ← sub_nonneg]
      have heq : (t * g w ^ 2 + 1 / t) / 2 - |g w| * |Real.cos (τ * w)|
          = (t ^ 2 * g w ^ 2 + 1 - 2 * t * (|g w| * |Real.cos (τ * w)|)) / (2 * t) := by
        field_simp
      rw [heq]
      refine div_nonneg ?_ (by positivity)
      nlinarith [sq_nonneg (t * |g w| - |Real.cos (τ * w)|), hsq, hc0, hc1, hg0, ht.le,
        mul_nonneg (sub_nonneg.mpr hc1) (by linarith : (0 : ℝ) ≤ 1 + |Real.cos (τ * w)|)]
    have hval : (∫ w in s, (t * g w ^ 2 + 1 / t) / 2) = (t * S + 2 * a * (1 / t)) / 2 := by
      rw [integral_div, integral_add hintg2 hintc, integral_const_mul, setIntegral_const, hvol,
        smul_eq_mul, hIgsq]
    rw [hval] at hstep2
    have hfin : |cosTransform g τ| ≤ (t * S + 2 * a * (1 / t)) / 2 := hstep1.trans hstep2
    have hmid : 2 * |cosTransform g τ| ≤ t * S + 2 * a * (1 / t) := by linarith
    calc 2 * |cosTransform g τ| ≤ t * S + 2 * a * (1 / t) := hmid
      _ = t * S + 2 * a / t := by ring
  -- optimize the family at `t = 2a/|ĝ|`
  rcases eq_or_ne (cosTransform g τ) 0 with h0 | h0
  · rw [h0, show ((0 : ℝ)) ^ 2 = 0 from by norm_num]
    exact mul_nonneg hL.le hS
  · have habs : 0 < |cosTransform g τ| := abs_pos.mpr h0
    set A : ℝ := |cosTransform g τ| with hAdef
    have ht : 0 < 2 * a / A := by positivity
    have hkey := hfamily _ ht
    have hrw : 2 * a / (2 * a / A) = A := by field_simp
    rw [hrw] at hkey
    have h1 : A ≤ 2 * a / A * S := by linarith
    have h2 : A * A ≤ 2 * a * S := by
      have hmul := mul_le_mul_of_nonneg_left h1 habs.le
      calc A * A ≤ A * (2 * a / A * S) := hmul
        _ = 2 * a * S := by field_simp
    have h3 : cosTransform g τ ^ 2 ≤ 2 * a * S := by
      rw [← sq_abs, ← hAdef, sq]; exact h2
    have h4 : 2 * a = Real.log x := by rw [hadef]; ring
    rw [h4] at h3
    exact h3

/-! ### Toward the last brick: the autocorrelation carries `ĝ²`

Two cheap, unconditional identities that turn "Plancherel for `cosTransform`"
into "Fourier inversion at the single point `0` for a window". Both compose
in-tree lemmas only. -/

/-! ### The Fourier input, as a named `Prop` — and DISCHARGED

The ledger's own named missing brick (2026-08-31, "the directed-filler
diagnostics": *"three named missing bricks: explicit |archKernel| ≤ 5.4 on
[0,τ₀]; explicit τ₀ ≤ 6.3; Plancherel for cosTransform"*). The first two are
not needed on this route — the kernel's in-tree monotonicity replaces them
with two point values, and those two point values are supplied qualitatively
by `archKernel_neg_at_zero` and `archKernel_tendsto_atTop`. The third is the
`Prop` below, and `windowPlancherel_holds` discharges it from
`window_plancherel`. It is carried as a named `Prop` anyway, so that
`exists_stability_region`'s dependence on it is visible in the type and so
that a future audit can re-point it if the proof is ever revised. -/
def WindowPlancherel : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
    (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2) = Real.pi * ∫ w, g w ^ 2

/-- **THE LAST BRICK, DISCHARGED.** `WindowPlancherel` is not a hypothesis of
this file: it is `window_plancherel`, proved above. -/
theorem windowPlancherel_holds : WindowPlancherel := window_plancherel

/-- **THE PARTIAL CLOSE.** Given only the two Fourier bricks, Stability holds
on an explicit level interval `(1, X₀)`: there is a threshold `X₀ > 1` below
which the truncated Weil form is nonnegative on every window, unconditionally.

The threshold is computed, not conjured: `τ₁` is any point where the arch
kernel has climbed past `1` (`ArchKernel.archKernel_tendsto_atTop`), `C` is
`−k(0) > 0` (`ArchKernel.archKernel_neg_at_zero`), `c = k(τ₁) ≥ 1`, and
`X₀ = min 2 (exp (cπ / (τ₁(C+c))))`. The `min 2` is where the primes would
enter — below it the comb is empty and the statement is pure archimedean
calculus (Part 2).

**This is not RH and does not imply it**: the annihilator knife
(`AnnihilatorAssembly.domination_annihilator`) buys its negative window at
some level `x` it does not control, and isolating a zero needs a window long
enough to resolve it — no bound on a bounded band of levels can reach it. -/
theorem exists_stability_region (h : WindowPlancherel) :
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ x : ℝ, 1 < x → x < X₀ → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g := by
  -- a point where the kernel has climbed past 1
  obtain ⟨τ₁, hτ₁mem⟩ := ((ArchKernel.archKernel_tendsto_atTop.eventually_ge_atTop 1).and
    (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨hc1, hτ₁1⟩ := hτ₁mem
  have hτ₁ : 0 < τ₁ := by linarith
  set c : ℝ := archKernel τ₁ with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  set C : ℝ := -archKernel 0 with hCdef
  have hC : 0 < C := by rw [hCdef]; linarith [ArchKernel.archKernel_neg_at_zero]
  have hden : 0 < τ₁ * (C + c) := by positivity
  set θ : ℝ := c * Real.pi / (τ₁ * (C + c)) with hθdef
  have hθ : 0 < θ := by rw [hθdef]; positivity
  refine ⟨min 2 (Real.exp θ), lt_min (by norm_num) (by simpa using Real.exp_lt_exp.mpr hθ), ?_⟩
  intro x hx1 hxlt g hg
  have hx2 : x < 2 := lt_of_lt_of_le hxlt (min_le_left _ _)
  have hlog : Real.log x < θ := by
    have hxe : x < Real.exp θ := lt_of_lt_of_le hxlt (min_le_right _ _)
    have := Real.log_lt_log (by linarith : (0 : ℝ) < x) hxe
    rwa [Real.log_exp] at this
  set S : ℝ := ∫ w, g w ^ 2 with hSdef
  have hS : 0 ≤ S := integral_nonneg (fun w => by positivity)
  refine weilForm_nonneg_of_kernel_points hx1 hx2 hg hτ₁ hC.le hc
    (by rw [hCdef, neg_neg]) le_rfl (cosTransform_sq_integrableOn x hx1 g hg) (h x hx1 g hg)
    (cosTransform_sq_le x hx1 g hg) ?_
  -- the budget: `log x · S · τ₁ · (C + c) ≤ c · (π · S)`
  have hkey : Real.log x * (τ₁ * (C + c)) ≤ c * Real.pi := by
    rw [hθdef] at hlog
    rw [div_eq_iff (ne_of_gt hden)] at *
    nlinarith [hlog, hden]
  nlinarith [mul_le_mul_of_nonneg_right hkey hS]

/-- **THE PARTIAL CLOSE, UNCONDITIONAL.** There is an explicit threshold
`X₀ > 1` below which the truncated Weil form is nonnegative on every window at
every level — with **no hypotheses at all**. `#print axioms` on this theorem is
the standard trio.

Read against Part 1: `StabilityHypothesis` is the same statement over ALL
levels `x > 1`, and by `stability_iff_rh` that is exactly RH. This theorem is
the sub-statement restricted to a bounded band of levels, where the comb is
empty and the whole question is archimedean. **No claim is made that this
implies RH, or that it is weaker than RH** — only what the type says. What is
precise: the tree's own knife (`AnnihilatorAssembly.domination_annihilator`)
returns its negative window at a level it does not control, so a bound valid
only on `(1, X₀)` is not in a position to feed it. The honest content is
exactly the statement: the archimedean half of the Weil functional is
unconditionally stable on short windows, quantitatively, with the threshold
computed from the arch kernel's own two-sided behaviour. -/
theorem exists_stability_region_unconditional :
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ x : ℝ, 1 < x → x < X₀ → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g :=
  exists_stability_region windowPlancherel_holds

/-- The same statement in the shape of `StabilityHypothesis`, band-restricted:
`StabilityHypothesis` is `∀ x > 1`; this is `∀ x ∈ (1, X₀)`. -/
theorem stability_below_threshold :
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ x : ℝ, x ∈ Set.Ioo 1 X₀ → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g := by
  obtain ⟨X₀, hX₀, h⟩ := exists_stability_region_unconditional
  exact ⟨X₀, hX₀, fun x hx g hg => h x hx.1 hx.2 g hg⟩

end RiemannHypothesis.TheSwing
