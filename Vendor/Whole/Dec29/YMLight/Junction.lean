import Vendor.Whole.Dec29.YMLight.Descent

/-!
# The junction: the blocked theory at the passage against a plaquette weight of curvature `P` (light layer)

Tom, 2026-12-29: "The junction. Compare their blocked theory at the passage with a plaquette weight of curvature P".

`PassageDescent` (`Descent.lean`) asks, at the junction, that the true box defect at side `ℓ s` be at most `defB ω s`, for a plaquette weight `ω`
with curvature bound `P` and `s = 2^{descentSteps P}·2`. Here that comparison is taken apart.

**The comparison is a free energy, superadditive in the period.** Let `F(T)` be the free energy of the true theory at bare `β` on the box
`ℓT × (2ℓs)³` minus that of the weight `ω` on the box `T × (2s)³` of the lattice blocked by `ℓ` (**`relF`**). Then
`1 − P_β(ℓs) = e^{F(2s) − 2F(s)} (1 − defB ω s)` (**`junction_identity`**, SameTable's `ratio_identity`), so the junction holds exactly when
`2F(s) ≤ F(2s)` (**`junction_iff`**). Any free energy per site cancels: if `F` is a constant times the volume on the two boxes, the two defects
are equal (**`junction_of_perSite`**). With a slack, `F(2s) − 2F(s) ≥ −η` gives `P_β(ℓs) ≤ D + η` whenever `defB ω s ≤ D`
(**`boxDefect_le_of_slack`**).

**Pointwise comparisons cannot give it.** A sandwich of the two theories by free energies per site `c₋ ≤ c₊` (what a pointwise bound on the
blocked density against `∏ ω`, integrated, gives) leaves the slack `−16(c₊ − c₋)s⁴`, the volume of the big box (**`slack_of_sandwich`**; sharp,
ym_gap's `BondMoving.D_sandwich_sharp`). On the descent box `s ≥ 2^{120}` any fixed difference of free energies per site swamps it. Alpöge and
Sussman's bounds on their blocked density are of this kind: `ActionBound` is pointwise, and `ColdExpansion.form` writes the density on cold fields
as `D(1)·exp(−x S_t + Σ_y f̃_y)`, exact but integrated only through per-site bounds. This is join 253's extensive slack seen at the junction.

**The matched weight.** Wilson's own weight at the passage coupling `P` has curvature bound `P` (`peak_wilson`), and its box defect is Wilson's,
`defB (wilson P) s = P_P(s)` (`defB_wilson`). With it the junction is a compression of Wilson's theory by the block `ℓ`, from bare `β` to `P`
(**`junction_wilson_iff`**, **`compression_of_slack`**): `P_β(ℓs) ≤ P_P(s) + η`. ym_gap's `CompressionDoor.CompressionAt` is this with `ℓ = 2`.
Here `F(T) = log Z_β(ℓT, (2ℓs)³) − log Z_P(T, (2s)³)` (**`relF_wilson`**). Read through their construction, `log Z_β` on the blocked box is
`log ∫` of their density at the passage, so `F` is their vacuum part `log D(1)` plus `log ⟨e^R⟩` in Wilson's theory at `P`, with
`R = −P(S_t − S_0) + Σ_y f̃_y` the local remainder their expansion leaves. `ColdExpansion.no_curvature_term` says `R` has no `F²` term: the coupling is
all in `x`, so `R` is irrelevant operators. The per-site part of both pieces cancels (`junction_of_perSite`). What the junction asks is the
own-period part.

**The hypothesis splits in two.**
* **`WilsonDescent P`**: SameTable's `Purer` at the `descentSteps P ≤ 4P + 8 log P + 118` Migdal–Kadanoff steps from Wilson's weight at `P`. It is
  finitely many inequalities between explicit integrals at one coupling, with no family and no limit. From it, **`box_at_passage`**:
  `P_P(2^{descentSteps P}·2) ≤ 1/100`, and **`uniformGap_at_passage`**: the uniform gap of the 4D lattice at the one coupling `P`. This is
  SameTable's `uniformGap_of_purer` with the entry made explicit: `descent_flat` in place of `exists_entry`. **Correction (`Steps.lean`):** as
  stated, down to the flat end, it is false. Below `a = 1/16` Migdal–Kadanoff outruns the true theory and `Purer` fails, so the chain stops at
  the crossover instead (`WilsonStop`).
* **`PassageCompression P λ η T`**: along the family, a block `ℓ` of physical length `≤ λ` with `P_β(ℓs) ≤ P_P(s) + η`.

**`physicalBox_of_compression`**, **`physical_gap_of_compression`**: with `η ≤ 1/500`, a box of physical size `≤ λ 2^{descentSteps P + 1}` and
defect `≤ 1/100 + η < 1/80` on the family, and for `SU(2)` a gap in physical units.

**What it teaches.** With the weight matched, everything that depends on `β` is one compression to the passage coupling. The confinement is at the
single coupling `P`. Their expansion is pointwise, so its bounds leave a volume slack: the passage needs the free energy of their blocked theory over
Wilson's at `P` to be extensive up to `η`, not merely bounded per site. The four tests:
1. *U(1).* The tests sit in `WilsonDescent`, not in the compression. The compression is matching between two scales and is blind to the group: two
   free photon theories have the same coupling-free Casimir term, and their relative free energy is extensive. At weak coupling `U(1)` has no gap,
   so a `WilsonDescent` step must fail.
2. *`L = e^{cβ}`.* The compression improves along that line: the block `ℓ` is the passage scale, `a ℓ ≤ λ`. Started instead from bare `β` with
   Migdal–Kadanoff's weight, the count `4β` makes `a 2^{4β}` grow (`MixCount`).
3. *Many flavours.* No asymptotic freedom means no passage.
4. *A first-order line.* A line between the bare coupling and `P` puts coexisting vacua in `F`, whose own-period part is then `≈ log 2`, and the
   compression fails there.

**What is not trivial and what is.** `junction_identity`, `junction_iff`, `junction_of_perSite`, `boxDefect_le_of_slack` and `slack_of_sandwich`
are algebra on `log Z`: they say what the junction is and what kind of bound cannot reach it. `box_at_passage` and `uniformGap_at_passage` are the
descent (`descent_flat`, `chain`) read at Wilson's weight. The assembly is the box chain. `PassageCompression` is open; `WilsonDescent` fails at its tail (`Steps.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.YMLight

open Real Filter Topology StatementsV3 RH.HurwitzGauge RH.TransferOperator RH.OneBox RH.OneTorusChain RH.OwnTorus RH.YmChainJoins
open RH.WeakCoupling RH.CurvatureBite RH.SameTable

/-- **The free energy of the true theory over the weight `ω`**: Wilson's theory at bare `β` on the box `ℓT × (ℓS)³`, against the weight `ω` on
the box `T × S³` of the lattice blocked by `ℓ`. -/
def relF (β : ℝ) (ℓ : ℕ) (ω : PlaqWeight 2) (T S : ℕ) : ℝ :=
  Real.log (boxZ 2 β (ℓ * T) (ℓ * S) (ℓ * S) (ℓ * S)) - Real.log (boxW ω T S S S)

/-- **The junction identity**: `1 − P_β(ℓs) = e^{F(2s) − 2F(s)} (1 − defB ω s)`. -/
theorem junction_identity (β : ℝ) (ℓ : ℕ) (ω : PlaqWeight 2) (s : ℕ) :
    1 - boxDefect 2 β (ℓ * s) =
      Real.exp (relF β ℓ ω (2 * s) (2 * s) - 2 * relF β ℓ ω s (2 * s)) * (1 - defB ω s) := by
  have e : 2 * (ℓ * s) = ℓ * (2 * s) := by ring
  unfold boxDefect defB relF
  rw [sub_sub_cancel, sub_sub_cancel, e]
  have hA2 : 0 < boxZ 2 β (ℓ * (2 * s)) (ℓ * (2 * s)) (ℓ * (2 * s)) (ℓ * (2 * s)) := siteZ_pos _ β
  have hA1 : 0 < boxZ 2 β (ℓ * s) (ℓ * (2 * s)) (ℓ * (2 * s)) (ℓ * (2 * s)) := siteZ_pos _ β
  rw [ratio_identity hA2 hA1 (boxW_pos ω _ _ _ _) (boxW_pos ω _ _ _ _)]
  congr 2
  ring

/-- **The junction holds exactly when the free energy of the true theory over `ω` is superadditive in the period.** -/
theorem junction_iff (β : ℝ) (ℓ : ℕ) (ω : PlaqWeight 2) (s : ℕ) :
    boxDefect 2 β (ℓ * s) ≤ defB ω s ↔ 2 * relF β ℓ ω s (2 * s) ≤ relF β ℓ ω (2 * s) (2 * s) := by
  have h := junction_identity β ℓ ω s
  have hc := one_sub_defB_pos ω s
  constructor
  · intro hp
    have h1 : 1 - defB ω s ≤ Real.exp (relF β ℓ ω (2 * s) (2 * s) - 2 * relF β ℓ ω s (2 * s)) * (1 - defB ω s) := by
      rw [← h]; linarith
    have h2 : 1 ≤ Real.exp (relF β ℓ ω (2 * s) (2 * s) - 2 * relF β ℓ ω s (2 * s)) :=
      le_of_mul_le_mul_right (by linarith) hc
    have h3 := Real.one_le_exp_iff.1 h2
    linarith
  · intro hl
    have h2 : 1 ≤ Real.exp (relF β ℓ ω (2 * s) (2 * s) - 2 * relF β ℓ ω s (2 * s)) := Real.one_le_exp_iff.2 (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 hc.le
    linarith

/-- **A free energy per site cancels from the junction**: if the true theory's free energy over `ω` is `c` times the volume on both boxes, the two
defects are equal. -/
theorem junction_of_perSite {β c : ℝ} {ℓ : ℕ} {ω : PlaqWeight 2} {s : ℕ}
    (h1 : relF β ℓ ω s (2 * s) = c * ((s : ℝ) * (2 * (s : ℝ)) ^ 3))
    (h2 : relF β ℓ ω (2 * s) (2 * s) = c * ((2 * (s : ℝ)) * (2 * (s : ℝ)) ^ 3)) :
    boxDefect 2 β (ℓ * s) = defB ω s := by
  have h := junction_identity β ℓ ω s
  rw [h1, h2, show c * ((2 * (s : ℝ)) * (2 * (s : ℝ)) ^ 3) - 2 * (c * ((s : ℝ) * (2 * (s : ℝ)) ^ 3)) = 0 by ring, Real.exp_zero,
    one_mul] at h
  linarith

/-- **The junction with a slack**: `F(2s) − 2F(s) ≥ −η` and `defB ω s ≤ D` give `P_β(ℓs) ≤ D + η`. -/
theorem boxDefect_le_of_slack {β η D : ℝ} {ℓ : ℕ} {ω : PlaqWeight 2} {s : ℕ} (hη : 0 ≤ η) (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (hslack : -η ≤ relF β ℓ ω (2 * s) (2 * s) - 2 * relF β ℓ ω s (2 * s)) (hd : defB ω s ≤ D) :
    boxDefect 2 β (ℓ * s) ≤ D + η := by
  have h := junction_identity β ℓ ω s
  have hc := one_sub_defB_pos ω s
  set X := relF β ℓ ω (2 * s) (2 * s) - 2 * relF β ℓ ω s (2 * s)
  have e1 : Real.exp (-η) ≤ Real.exp X := Real.exp_le_exp.2 hslack
  have e2 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have h3 : Real.exp (-η) * (1 - defB ω s) ≤ Real.exp X * (1 - defB ω s) := mul_le_mul_of_nonneg_right e1 hc.le
  have h4 : Real.exp (-η) * (1 - D) ≤ Real.exp (-η) * (1 - defB ω s) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have h5 : (1 - η) * (1 - D) ≤ Real.exp (-η) * (1 - D) := mul_le_mul_of_nonneg_right e2 (by linarith)
  have h6 : 0 ≤ η * D := mul_nonneg hη hD0
  nlinarith

/-- **A sandwich by free energies per site leaves the volume as slack**: `F(s) ≤ c₊·vol` on the small box and `c₋·vol ≤ F(2s)` on the big one give
only `F(2s) − 2F(s) ≥ −16(c₊ − c₋)s⁴`. -/
theorem slack_of_sandwich {β cm cp : ℝ} {ℓ : ℕ} {ω : PlaqWeight 2} {s : ℕ}
    (h1 : relF β ℓ ω s (2 * s) ≤ cp * ((s : ℝ) * (2 * (s : ℝ)) ^ 3))
    (h2 : cm * ((2 * (s : ℝ)) * (2 * (s : ℝ)) ^ 3) ≤ relF β ℓ ω (2 * s) (2 * s)) :
    -(16 * (cp - cm) * (s : ℝ) ^ 4) ≤ relF β ℓ ω (2 * s) (2 * s) - 2 * relF β ℓ ω s (2 * s) := by
  nlinarith

/-! ## The matched weight: Wilson's own at the passage coupling -/

/-- With Wilson's weight at `P`, the free energy over it is `log Z_β(ℓT, (ℓS)³) − log Z_P(T, S³)`. -/
theorem relF_wilson {β P : ℝ} (hP : 0 ≤ P) (ℓ T S : ℕ) :
    relF β ℓ (wilson 2 hP) T S = Real.log (boxZ 2 β (ℓ * T) (ℓ * S) (ℓ * S) (ℓ * S)) - Real.log (boxZ 2 P T S S S) := by
  unfold relF
  rw [boxW_wilson]

/-- **With the matched weight the junction is a compression**: `P_β(ℓs) ≤ P_P(s)` exactly when the free energy of Wilson's theory at `β` over
Wilson's theory at `P` is superadditive in the period. -/
theorem junction_wilson_iff {β P : ℝ} (hP : 0 ≤ P) (ℓ s : ℕ) :
    boxDefect 2 β (ℓ * s) ≤ boxDefect 2 P s ↔
      2 * relF β ℓ (wilson 2 hP) s (2 * s) ≤ relF β ℓ (wilson 2 hP) (2 * s) (2 * s) := by
  rw [← defB_wilson hP]
  exact junction_iff β ℓ _ s

theorem zero_le_boxDefect {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : 0 ≤ boxDefect 2 β L₀ := by
  have h1 := ((box_boxZ 2 hβ).spec (2 * L₀) (2 * L₀) (2 * L₀)).sq_le hL₀
  have h2 : 0 < boxZ 2 β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  unfold boxDefect
  have := (div_le_one (pow_pos h2 2)).2 h1
  linarith

/-- **The compression from the slack**: `F(2s) − 2F(s) ≥ −η` against Wilson's weight at `P` gives `P_β(ℓs) ≤ P_P(s) + η`. -/
theorem compression_of_slack {β P η : ℝ} (hP : 0 ≤ P) {ℓ s : ℕ} (hs : 2 ≤ s) (hη : 0 ≤ η)
    (hslack : -η ≤ relF β ℓ (wilson 2 hP) (2 * s) (2 * s) - 2 * relF β ℓ (wilson 2 hP) s (2 * s)) :
    boxDefect 2 β (ℓ * s) ≤ boxDefect 2 P s + η := by
  have h0 := zero_le_boxDefect hP hs
  have h1 : boxDefect 2 P s ≤ 1 := by linarith [one_sub_defB_pos (wilson 2 hP) s, defB_wilson hP s]
  exact boxDefect_le_of_slack hη h0 h1 hslack (defB_wilson hP s).le

/-- **Wilson's descent at the passage coupling** (false as stated at its strong-coupling tail, `Steps.lean`): SameTable's `Purer` at each of the `descentSteps P` Migdal–Kadanoff steps from Wilson's
weight at `P`. One coupling, finitely many inequalities. -/
def WilsonDescent (P : ℝ) (hP : 0 ≤ P) : Prop :=
  ∀ i < descentSteps P, Purer (mkIter i (wilson 2 hP)) (2 ^ (descentSteps P - 1 - i) * 2)

/-- **The box at the passage coupling**: from Wilson's descent at `P ≥ 1`, `P_P(2^{descentSteps P}·2) ≤ 1/100`. -/
theorem box_at_passage {P : ℝ} (hP : 1 ≤ P) (h : WilsonDescent P (zero_le_one.trans hP)) :
    boxDefect 2 P (2 ^ descentSteps P * 2) ≤ 1 / 100 := by
  have := boxDefect_le_of_descent (ℓ := 1) hP (peak_wilson (zero_le_one.trans hP))
    (le_of_eq (by rw [one_mul, defB_wilson])) h
  simpa only [one_mul] using this

/-- **The uniform gap of the 4D lattice at the one coupling `P`**, from Wilson's descent there. -/
theorem uniformGap_at_passage {P : ℝ} (hP : 1 ≤ P) (h : WilsonDescent P (zero_le_one.trans hP)) : UniformGap 2 P :=
  uniformGap_of_smallBox (zero_le_one.trans hP)
    ⟨2 ^ descentSteps P * 2, by have := Nat.one_le_two_pow (n := descentSteps P); omega,
      (box_at_passage hP h).trans_lt (by norm_num)⟩

/-- **The compression to the passage along a family**: eventually a block `ℓ` of physical length at most `λ` with `P_β(ℓs) ≤ P_P(s) + η`,
`s = 2^{descentSteps P}·2`. -/
def PassageCompression (P lam η : ℝ) (T : Tori) : Prop :=
  ∀ᶠ x in T.l, ∃ ℓ : ℕ, 0 < ℓ ∧ T.a x * ℓ ≤ lam ∧
    boxDefect 2 (T.β x) (ℓ * (2 ^ descentSteps P * 2)) ≤ boxDefect 2 P (2 ^ descentSteps P * 2) + η

/-- **The compression and the descent at `P` put one box of bounded physical size on the family.** -/
theorem physicalBox_of_compression {P lam η : ℝ} {T : Tori} (hP : 1 ≤ P) (hlam : 0 < lam) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 500)
    (hd : WilsonDescent P (zero_le_one.trans hP)) (h : PassageCompression P lam η T) : PhysicalBox 2 T.l T.β T.a := by
  have hb := box_at_passage hP hd
  set n := descentSteps P with hn
  have hpow : (0 : ℝ) < ((2 ^ n * 2 : ℕ) : ℝ) := by positivity
  refine ⟨lam * ((2 ^ n * 2 : ℕ) : ℝ), 1 / 100 + η, by positivity, by positivity, by linarith, ?_⟩
  filter_upwards [h] with x ⟨ℓ, hℓ, hside, hc⟩
  have hL : 2 ≤ ℓ * (2 ^ n * 2) := by
    have h1 : 2 ≤ 2 ^ n * 2 := by have := Nat.one_le_two_pow (n := n); omega
    exact h1.trans (Nat.le_mul_of_pos_left _ hℓ)
  refine ⟨ℓ * (2 ^ n * 2), hL, ?_, by linarith⟩
  have e : T.a x * ((ℓ * (2 ^ n * 2) : ℕ) : ℝ) = (T.a x * ℓ) * ((2 ^ n * 2 : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hside hpow.le

/-- **A gap in physical units for `SU(2)`** from the compression to the passage and Wilson's descent at the one coupling `P`. -/
theorem physical_gap_of_compression {P lam η : ℝ} {T : Tori} (hP : 1 ≤ P) (hlam : 0 < lam) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 500)
    (hd : WilsonDescent P (zero_le_one.trans hP)) (h : PassageCompression P lam η T) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in T.l, HasRatio (transfer 2 (T.side x) (T.β x)) (Real.exp (-(Δ * T.a x))) :=
  gap_of_far (far_of_physicalBox (physicalBox_of_compression hP hlam hη0 hη hd h))

end RH.YMLight
