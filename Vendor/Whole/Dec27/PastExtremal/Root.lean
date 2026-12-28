import Vendor.Whole.Dec25.WaveDoors.BandWalk
import Vendor.Whole.Dec27.ClosedLine.FullStep
import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.Whole.Dec25.SpectralWeight.SlabRatio

/-!
# The root: every state above the vacuum is past extremal

Tom, 2026-12-27: "what should be the root be for our proof", then "Write it".

A step with a vacuum is read in holes at a number `q`: a state of value `l` is the hole of value `(q + 1) l / vac`,
mass a quarter of that and spin `√q / 2` (`RH.HeckeHoles.kerrDelta`), so the vacuum itself is the photon `q + 1`. The root
of the proof is one statement about such a step: **every state above the vacuum is in the band** (`Step.Root`), that is its
hole has no two horizons; strictly, it has none (`Step.StrictRoot`). The vacuum is the one state outside
(`Step.vacuum_two_horizons`).

The tree had the band and its shapes (`RH.WaveDoors.Band`, `band_iff_no_two_horizons`, `Dec25/WaveDoors/Band.lean`), the waves
and the Hurwitz walk as pairs in it (`RH.WaveDoors.bandPairs`, `both_inputs_iff_band`, `BandWalk.lean`), the gauge side in holes
(`RH.ClosedLine.FullStep.PastBy`, `uniformGap_iff_past`, `Dec27/ClosedLine/FullStep.lean`), and the Ramanujan bound of the
supersingular network at every prime level (`RH.FltInputs.ramanujan_every_level`). Here they are one statement with three
instances.

* **Proved, the network of curves.** `brandt_root`: every half-step family with the Ramanujan bound is a root; its vacuum is the
  constant observable, of value `q + 1` (`vacuum_eigen`). `every_level_root`: so the supersingular curves of every prime level `p`,
  the step at every prime `ℓ ≠ p`, with no hypothesis left: the integrality inputs are
  `RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional` and `…BetaC…`.
* **Open, the waves of the billiard.** `rp_iff_root`: `RamanujanPetersson` (Root I's arithmetic input) holds exactly when the step
  of every odd Hecke wave at every prime, vacuum the constant of value `p + 1`, is a root.
* **Open, the 4D lattice at weak coupling.** `pastBy_one_iff`: `PastBy q 1 T` is a vacuum with every state above it strictly in the
  band (`StrictRootAt q T`). `uniformGap_iff_root`: the volume-uniform gap of the 4D `SU(N)` lattice is one `q > 1` at which the
  transfer operator of every large volume is a strict root. Proved for `SU(2)` up to `β = 2/5` and for every `SU(N)` up to
  `β = 1/14` (`root_two_fifths`, `root_fourteenth`).
* `root_instances`: the three at once.

**Where the instances differ.** The network and the waves are each a root at every prime, each prime its own `q`, the edge
allowed. The lattice is a strict root at one `q` for every volume. Both are uniform: over the primes for the arithmetic, over the
volumes for the gauge field.

**Triviality check.** `Root` is not vacuous: the vacuum's own hole is outside the band whenever `q ≠ 1`
(`vacuum_two_horizons`), and the band is a real inequality (`RH.WaveDoors.band_example`). `rp_iff_root` and `uniformGap_iff_root`
are restatements of the tree's `rp_iff_band` and `uniformGap_iff_past`: they put the two open inputs in one statement and do not
make either easier. `brandt_root` has content: from a norm bound on the mass-weighted observables of sum zero it bounds every
eigenvalue there, using that the masses are positive.

**What is not here.** The other inputs of Root I (`WaveZerosOnLine`, `LimitsAreArea`, `ContinuumCore`) and Root II. A theorem
carrying the network's root to the waves or to the lattice: the root is shared, not transferred.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PastExtremal

open Real RH.HeckeHoles RH.WaveDoors

/-! ## The root -/

/-- **A step, read in holes at `q`**: the value `vac` of its vacuum and the values `vals` of the states above it. -/
structure Step where
  q : ℝ
  vac : ℝ
  vals : Set ℝ

namespace Step

/-- The hole of a state of value `l`: `(q + 1) l / vac`. The vacuum is the photon `q + 1`; the hole has mass a quarter of it
and spin `√q / 2`. -/
def hole (S : Step) (l : ℝ) : ℝ := (S.q + 1) * l / S.vac

/-- **The root**: every state above the vacuum is in the band. -/
def Root (S : Step) : Prop := ∀ l ∈ S.vals, Band (S.hole l) S.q

/-- **The strict root**: every state above the vacuum is strictly inside the band. -/
def StrictRoot (S : Step) : Prop := ∀ l ∈ S.vals, S.hole l ^ 2 < 4 * S.q

theorem StrictRoot.root {S : Step} (h : S.StrictRoot) : S.Root := fun l hl => (h l hl).le

theorem hole_vac {S : Step} (h : S.vac ≠ 0) : S.hole S.vac = S.q + 1 := by
  unfold hole; field_simp

/-- **The root is no two horizons**: every state above the vacuum has a hole with no two distinct real horizons. -/
theorem root_iff_no_two_horizons {S : Step} (hq : 0 ≤ S.q) : S.Root ↔ ∀ l ∈ S.vals,
    ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (S.hole l / 4) (√S.q / 2) r₁ = 0 ∧ kerrDelta (S.hole l / 4) (√S.q / 2) r₂ = 0 :=
  forall₂_congr fun _ _ => band_iff_no_two_horizons hq

/-- **The strict root is no horizon**: every state above the vacuum has a hole with no real horizon. -/
theorem strictRoot_iff_no_horizon {S : Step} (hq : 0 ≤ S.q) : S.StrictRoot ↔ ∀ l ∈ S.vals,
    ∀ r : ℝ, kerrDelta (S.hole l / 4) (√S.q / 2) r ≠ 0 :=
  forall₂_congr fun _ _ => (hole_no_horizon_iff hq _).symm

/-- **The vacuum is the state with two horizons**: for `q ≥ 0`, `q ≠ 1`, the vacuum's own hole is outside the band. -/
theorem vacuum_two_horizons {S : Step} (h0 : S.vac ≠ 0) (hq : 0 ≤ S.q) (h1 : S.q ≠ 1) :
    ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (S.hole S.vac / 4) (√S.q / 2) r₁ = 0 ∧
      kerrDelta (S.hole S.vac / 4) (√S.q / 2) r₂ = 0 := by
  rw [hole_two_horizons_iff hq, hole_vac h0]
  have h2 : 0 < (S.q - 1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 h1)))
  nlinarith

/-- The hole's mass in the normalisation of `RH.ClosedLine.Overspin.holeMass`. -/
theorem holeMass_eq_hole (S : Step) (l : ℝ) : RH.ClosedLine.Overspin.holeMass S.q (l / S.vac) = S.hole l / 4 := by
  unfold RH.ClosedLine.Overspin.holeMass hole; ring

end Step

/-! ## Proved: the network of curves -/

open YangMills

/-- The step of a half-step family: the vacuum is the constant observable, of value `q + 1` (`vacuum_eigen`); the states above
it are the eigenvectors of weighted sum zero. -/
def brandtStep {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) : Step :=
  ⟨F.q, F.q + 1, {l | ∃ u : ι → ℝ, u ≠ 0 ∧ ∑ i, F.mass i * u i = 0 ∧ ∀ i, ∑ j, (F.count i j : ℝ) * u j = l * u i}⟩

/-- The constant observable is the vacuum: its value is `q + 1` (Ward). -/
theorem vacuum_eigen {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (i : ι) :
    ∑ j, (F.count i j : ℝ) * 1 = ((F.q : ℝ) + 1) * 1 := by
  simp only [mul_one]; exact_mod_cast F.ward i

/-- **The network is a root**: a half-step family with the Ramanujan bound has every state above its vacuum in the band. -/
theorem brandt_root {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) : (brandtStep F).Root := by
  rintro l ⟨u, hu, hs, he⟩
  have hhole : (brandtStep F).hole l = l := by
    have hq1 : (F.q : ℝ) + 1 ≠ 0 := by positivity
    simp only [Step.hole, brandtStep]; field_simp
  rw [hhole]
  show l ^ 2 ≤ 4 * (F.q : ℝ)
  have h := hR u hs
  simp only [he, mul_pow] at h
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hc; push Not at hc; exact hu (funext hc)
  have hpos : 0 < ∑ i, F.mass i * u i ^ 2 :=
    Finset.sum_pos' (fun j _ => mul_nonneg (F.mass_pos j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (F.mass_pos i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩
  have h2 : ∑ i, F.mass i * (l ^ 2 * u i ^ 2) = l ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at h
  exact le_of_mul_le_mul_right h hpos

open ModularCurve in
/-- **Proved at every prime level**: on the supersingular curves of level 1 mod `p`, the step at every prime `ℓ ≠ p` (the counts
the transposed supersingular Hecke matrix, the masses one over the widths) is a root. No hypothesis beyond the finiteness of
the places: the integrality of the degeneracy maps is `RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional`. -/
theorem every_level_root (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧
      (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ
        (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
        (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧ (brandtStep F).Root := by
  obtain ⟨F, h1, h2, h3, h4⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  exact ⟨F, h1, h2, h3, brandt_root F h4⟩

/-! ## Open: the waves of the billiard -/

open RH.GravityLaw.WaveRamanujan RH.BilliardBound

/-- The step of a Hecke wave at a prime: the vacuum is the constant, of value `p + 1`; the state above it is the wave, of value
`Re λ_p`. -/
def waveStep (lam : ℕ → ℂ) (p : ℕ) : Step := ⟨p, p + 1, {(lam p).re}⟩

theorem waveStep_hole (lam : ℕ → ℂ) (p : ℕ) : (waveStep lam p).hole (lam p).re = (lam p).re := by
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  simp only [Step.hole, waveStep]; field_simp

/-- **Root I's arithmetic input is the root on the waves**: `RamanujanPetersson` holds exactly when the step of every odd Hecke
wave at every prime is a root. -/
theorem rp_iff_root : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → (waveStep lam p).Root := by
  rw [rp_iff_band]
  refine forall_congr' fun ψ => forall_congr' fun s => forall_congr' fun lam => forall_congr' fun _ =>
    forall_congr' fun p => forall_congr' fun _ => ?_
  constructor
  · intro h l hl
    simp only [waveStep, Set.mem_singleton_iff] at hl
    subst hl
    rw [waveStep_hole]; exact h
  · intro h
    have h1 := h (lam p).re (Set.mem_singleton _)
    rwa [waveStep_hole] at h1

/-! ## Open: the 4D lattice at weak coupling -/

open RH.TransferOperator RH.ClosedLine.FullStep

section operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The step of an operator `T` with a vacuum `Ω` of value `lam`, read at `q`: the states above it are the eigenvectors
orthogonal to `Ω`. -/
def opStep (q : ℝ) (T : H →L[ℝ] H) (lam : ℝ) (Ω : H) : Step :=
  ⟨q, lam, {l | ∃ f : H, inner ℝ Ω f = 0 ∧ f ≠ 0 ∧ T f = l • f}⟩

/-- `T` has a vacuum, and at `q` every state above it is strictly in the band. -/
def StrictRootAt (q : ℝ) (T : H →L[ℝ] H) : Prop :=
  ∃ (lam : ℝ) (Ω : H), 0 < lam ∧ ‖Ω‖ = 1 ∧ T Ω = lam • Ω ∧ (opStep q T lam Ω).StrictRoot

/-- **Past extremal is the strict root**: `PastBy q 1 T` holds exactly when `T` has a vacuum and every state above it is
strictly inside the band at `q`. -/
theorem pastBy_one_iff {q : ℝ} (hq : 0 ≤ q) (T : H →L[ℝ] H) : PastBy q 1 T ↔ StrictRootAt q T := by
  unfold PastBy StrictRootAt
  refine exists_congr fun lam => exists_congr fun Ω =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  have e : ∀ l : ℝ, RH.ClosedLine.Overspin.holeMass q (l / lam) = (opStep q T lam Ω).hole l / 4 :=
    fun l => Step.holeMass_eq_hole (opStep q T lam Ω) l
  constructor
  · rintro h l ⟨f, ho, hne, hl⟩
    have h1 := (h f ho hne l hl).1
    rw [e] at h1
    exact (hole_no_horizon_iff hq _).1 h1
  · intro h f ho hne l hl
    have h1 : (opStep q T lam Ω).hole l ^ 2 < 4 * q := h l ⟨f, ho, hne, hl⟩
    refine ⟨?_, ?_⟩
    · rw [e]; exact (hole_no_horizon_iff hq _).2 h1
    · rw [e, one_mul]
      have h2 : |(opStep q T lam Ω).hole l| ≤ 2 * √q := (band_iff_abs hq).1 h1.le
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith

end operators

/-- **The Yang–Mills gap is the strict root at one `q`, in every large volume**: for every `SU(N)` and `β ≥ 0`, a gap that does
not depend on the volume is one `q > 1` at which the transfer operator of every large volume has a vacuum and every state above
it strictly in the band. -/
theorem uniformGap_iff_root {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    UniformGap N β ↔ ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt q (transfer N L β) := by
  rw [uniformGap_iff_past hβ]
  refine exists_congr fun q => ?_
  constructor
  · rintro ⟨hq, L₀, h⟩
    exact ⟨hq, L₀, fun L _ hL => (pastBy_one_iff (by linarith) _).1 (h L hL)⟩
  · rintro ⟨hq, L₀, h⟩
    exact ⟨hq, L₀, fun L _ hL => (pastBy_one_iff (by linarith) _).2 (h L hL)⟩

/-- **Proved for `SU(2)` up to `β = 2/5`.** -/
theorem root_two_fifths {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 2 / 5) :
    ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt q (transfer 2 L β) :=
  (uniformGap_iff_root hβ).1 (RH.PatchGap.uniformGap_two_fifths hβ hb)

/-- **Proved for every `SU(N)` up to `β = 1/14`.** -/
theorem root_fourteenth (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hb : β ≤ 1 / 14) :
    ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt q (transfer N L β) :=
  (uniformGap_iff_root hβ).1 (RH.SpectralWeight.uniformGap_fourteenth N hβ hb)

/-! ## The three at once -/

/-- **The root and its three instances**: proved on the network of curves; Root I's `RamanujanPetersson` on the waves; the
volume-uniform gap on the 4D lattice. -/
theorem root_instances :
    (∀ {ι : Type} [Fintype ι] (F : HalfStepFamily ι), F.Ramanujan → (brandtStep F).Root) ∧
    (RamanujanPetersson ↔
      ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → (waveStep lam p).Root) ∧
    (∀ (N : ℕ) {β : ℝ}, 0 ≤ β →
      (UniformGap N β ↔ ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt q (transfer N L β))) :=
  ⟨fun F hR => brandt_root F hR, rp_iff_root, fun _ _ hβ => uniformGap_iff_root hβ⟩

end RH.PastExtremal

#print axioms RH.PastExtremal.Step.vacuum_two_horizons
#print axioms RH.PastExtremal.Step.root_iff_no_two_horizons
#print axioms RH.PastExtremal.Step.strictRoot_iff_no_horizon
#print axioms RH.PastExtremal.brandt_root
#print axioms RH.PastExtremal.every_level_root
#print axioms RH.PastExtremal.rp_iff_root
#print axioms RH.PastExtremal.pastBy_one_iff
#print axioms RH.PastExtremal.uniformGap_iff_root
#print axioms RH.PastExtremal.root_two_fifths
#print axioms RH.PastExtremal.root_fourteenth
#print axioms RH.PastExtremal.root_instances
