-- PORT: YMSpec.OSReconstruction, YMSpec.V3Content and YMCentre.Reflection.ShiftedLogConvex are not on disk;
-- PairStepSupport supplies the declarations of them used here.
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.ContinuumPair.PairStepSupport

/-! # Continuum pair step: kinematic identities (Claude, 2026-12-14)

Isolated scratch packet. Imports canonical `lean/src` modules only; nothing here changes them.
Kinematic infrastructure, not mass-gap progress: no estimate on the Wilson measure is proved.

For the affine density observable `latObs O y U = z * (localWilsonDensity N L U y - c)` centred at the
site-0 Wilson mean `c`, the raw approximants `YMSpec.wilsonSchwingerApprox` (raw moments, not connected)
are: `n = 0` gives `1`, `n = 1` gives `0`, `n = 2` gives `z ^ 2 * latticeCov` at the two lattice sites.
`PairStepAndAnchor` (MAP §3) is the `n = 2` step bound plus the pair anchor of `lat_nonGaussian_actionObs`
written on `latticeCov`; `pairStepAndAnchor_iff` and `pairStepAndAnchor_of_data` relate the two forms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Continuum.PairStep

open StatementsV3 Filter

/-! ## 1. Lattice identities for the affine density observable -/

section Lattice

variable {N L : ℕ} [NeZero L] (β : ℝ)

/-- Torus translation invariance: the Wilson mean of the local density at any site is the one at `0`. -/
theorem siteMean_eq (y : LatticeSite L) :
    wilsonExpectation N L β (fun U => localWilsonDensity N L U y) =
      wilsonExpectation N L β (fun U => localWilsonDensity N L U 0) := by
  have hfun : (fun U => localWilsonDensity N L U y) =
      fun U => localWilsonDensity N L (configShift y U) 0 := by
    funext U
    have h := localWilsonDensity_configShift N L U 0 y
    rw [zero_add] at h
    exact h
  rw [hfun]
  exact YMCentre.Reflection.wilsonExpectation_configShift N L β y (fun V => localWilsonDensity N L V 0)

/-- The Wilson mean of `z * (s_y - c)` is `z * (⟨s_y⟩ - c)`. -/
theorem mean_affine (z c : ℝ) (y : LatticeSite L) :
    wilsonExpectation N L β (fun U => z * (localWilsonDensity N L U y - c)) =
      z * (wilsonExpectation N L β (fun U => localWilsonDensity N L U y) - c) := by
  have hcont := localWilsonDensity_continuous N L y
  have hlin := YMSpec.V3Content.wE_lin4 (N := N) (L := L) β z 0 0 (-(z * c))
    (fun U => localWilsonDensity N L U y) (fun U => localWilsonDensity N L U y)
    (fun U => localWilsonDensity N L U y) hcont hcont hcont
  have hf : (fun U => z * (localWilsonDensity N L U y - c)) = fun U =>
      z * localWilsonDensity N L U y + 0 * localWilsonDensity N L U y +
        0 * localWilsonDensity N L U y + -(z * c) := by
    funext U
    ring
  rw [hf, hlin]
  ring

/-- Raw second moment of the affine observable centred at the site-0 mean: `z ^ 2` times the
density covariance. The one-point terms vanish because every site has the site-0 mean. -/
theorem raw_pair_eq_cov (z c : ℝ) (y y' : LatticeSite L)
    (hc : c = wilsonExpectation N L β (fun U => localWilsonDensity N L U 0)) :
    wilsonExpectation N L β (fun U => z * (localWilsonDensity N L U y - c) *
        (z * (localWilsonDensity N L U y' - c))) =
      z ^ 2 * (wilsonExpectation N L β
          (fun U => localWilsonDensity N L U y * localWilsonDensity N L U y') -
        wilsonExpectation N L β (fun U => localWilsonDensity N L U y) *
          wilsonExpectation N L β (fun U => localWilsonDensity N L U y')) := by
  have hrc := YMSpec.V3Content.renorm_connected (N := N) (L := L) β z c
    (fun U => localWilsonDensity N L U y) (fun U => localWilsonDensity N L U y')
    (localWilsonDensity_continuous N L y) (localWilsonDensity_continuous N L y')
  have h1 : wilsonExpectation N L β (fun U => z * (localWilsonDensity N L U y - c)) = 0 := by
    rw [mean_affine, siteMean_eq, ← hc, sub_self, mul_zero]
  have h1' : wilsonExpectation N L β (fun U => z * (localWilsonDensity N L U y' - c)) = 0 := by
    rw [mean_affine, siteMean_eq, ← hc, sub_self, mul_zero]
  rw [h1, h1', zero_mul, sub_zero] at hrc
  exact hrc

end Lattice

/-! ## 2. The raw approximants `wilsonSchwingerApprox` for `n = 0, 1, 2` (any `N`, any label type) -/

section Approximant

variable {N L : ℕ}

/-- `n = 0`: the empty product has Wilson mean `1`. No hypothesis on the observable. -/
theorem approx_zero_eq_one (hL : 0 < L) (a β : ℝ) {Obs : Type}
    (latObs : Obs → LatticeSite L → LatticeConfig N L → ℝ) (ops : Fin 0 → Obs)
    (xs : Fin 0 → Spacetime4D) :
    YMSpec.wilsonSchwingerApprox N L hL a β latObs 0 ops xs = 1 := by
  have : NeZero L := ⟨hL.ne'⟩
  have hf : (fun U => ∏ i : Fin 0, latObs (ops i) (continuumToLattice L a (xs i)) U) =
      fun _ => (1 : ℝ) := by
    funext U
    exact Fin.prod_univ_zero _
  unfold YMSpec.wilsonSchwingerApprox
  rw [hf]
  exact wilsonExpectation_const N L β 1

/-- `n = 1`: the affine observable centred at the site-0 mean has raw one-point value `0`. -/
theorem approx_one_eq_zero (hL : 0 < L) (a β z c : ℝ) {Obs : Type}
    (latObs : Obs → LatticeSite L → LatticeConfig N L → ℝ) (ops : Fin 1 → Obs)
    (xs : Fin 1 → Spacetime4D)
    (h0 : ∀ y U, latObs (ops 0) y U = z * (localWilsonDensity N L U y - c))
    (hc : c = @wilsonExpectation N L ⟨hL.ne'⟩ β (fun U => localWilsonDensity N L U 0)) :
    YMSpec.wilsonSchwingerApprox N L hL a β latObs 1 ops xs = 0 := by
  have : NeZero L := ⟨hL.ne'⟩
  have hf : (fun U => ∏ i : Fin 1, latObs (ops i) (continuumToLattice L a (xs i)) U) =
      fun U => z * (localWilsonDensity N L U (continuumToLattice L a (xs 0)) - c) := by
    funext U
    rw [Fin.prod_univ_one, h0]
  unfold YMSpec.wilsonSchwingerApprox
  rw [hf, mean_affine, siteMean_eq, ← hc, sub_self, mul_zero]

/-- `n = 2`: the raw two-point value is `z ^ 2` times the density covariance at the two sites. -/
theorem approx_two_eq_cov (hL : 0 < L) (a β z c : ℝ) {Obs : Type}
    (latObs : Obs → LatticeSite L → LatticeConfig N L → ℝ) (ops : Fin 2 → Obs)
    (xs : Fin 2 → Spacetime4D)
    (h0 : ∀ y U, latObs (ops 0) y U = z * (localWilsonDensity N L U y - c))
    (h1 : ∀ y U, latObs (ops 1) y U = z * (localWilsonDensity N L U y - c))
    (hc : c = @wilsonExpectation N L ⟨hL.ne'⟩ β (fun U => localWilsonDensity N L U 0)) :
    YMSpec.wilsonSchwingerApprox N L hL a β latObs 2 ops xs =
      z ^ 2 * YMSpec.V3Content.latticeCov N L hL β (continuumToLattice L a (xs 0))
        (continuumToLattice L a (xs 1)) := by
  have : NeZero L := ⟨hL.ne'⟩
  have hf : (fun U => ∏ i : Fin 2, latObs (ops i) (continuumToLattice L a (xs i)) U) =
      fun U => z * (localWilsonDensity N L U (continuumToLattice L a (xs 0)) - c) *
        (z * (localWilsonDensity N L U (continuumToLattice L a (xs 1)) - c)) := by
    funext U
    rw [Fin.prod_univ_two, h0, h1]
  unfold YMSpec.wilsonSchwingerApprox YMSpec.V3Content.latticeCov
  rw [hf]
  exact raw_pair_eq_cov β z c _ _ hc

end Approximant

/-! ## 3. The requested `SU(2)` statements with label type `Unit` (MAP §4) -/

/-- MAP §4 target. The approximant is a raw moment; it equals `z ^ 2 * latticeCov` because `c` is the
site-0 mean, which every site shares. -/
theorem schwingerApprox_two_eq_cov {L : ℕ} (hL : 0 < L) (a β z c : ℝ)
    (latObs : Unit → LatticeSite L → LatticeConfig 2 L → ℝ)
    (hobs : ∀ y U, latObs () y U = z * (localWilsonDensity 2 L U y - c))
    (hc : c = @wilsonExpectation 2 L ⟨hL.ne'⟩ β (fun U => localWilsonDensity 2 L U 0))
    (x x' : Spacetime4D) :
    YMSpec.wilsonSchwingerApprox 2 L hL a β latObs 2 ![(), ()] ![x, x'] =
      z ^ 2 * YMSpec.V3Content.latticeCov 2 L hL β (continuumToLattice L a x)
        (continuumToLattice L a x') :=
  approx_two_eq_cov hL a β z c latObs ![(), ()] ![x, x'] hobs hobs hc

/-- MAP §4 companion: the `n = 1` value is `0`. -/
theorem schwingerApprox_one_eq_zero {L : ℕ} (hL : 0 < L) (a β z c : ℝ)
    (latObs : Unit → LatticeSite L → LatticeConfig 2 L → ℝ)
    (hobs : ∀ y U, latObs () y U = z * (localWilsonDensity 2 L U y - c))
    (hc : c = @wilsonExpectation 2 L ⟨hL.ne'⟩ β (fun U => localWilsonDensity 2 L U 0))
    (x : Spacetime4D) :
    YMSpec.wilsonSchwingerApprox 2 L hL a β latObs 1 ![()] ![x] = 0 :=
  approx_one_eq_zero hL a β z c latObs ![()] ![x] hobs hc

/-- MAP §4 companion: the `n = 0` value is `1` (it needs neither `hobs` nor `hc`). -/
theorem schwingerApprox_zero_eq_one {L : ℕ} (hL : 0 < L) (a β : ℝ)
    (latObs : Unit → LatticeSite L → LatticeConfig 2 L → ℝ) :
    YMSpec.wilsonSchwingerApprox 2 L hL a β latObs 0 ![] ![] = 1 :=
  approx_zero_eq_one hL a β latObs ![] ![]

/-! ## 4. The pair statement of MAP §3 -/

/-- MAP §3 `PairStepAndAnchor`: the pair anchor `c0 ≤ z_k ^ 2 Cov_k(0, e_0)` eventually, and the
geometric step bound for `z_k ^ 2 Cov_k(x, x')` at every pair `x ≠ x'`. A `Prop`; not proved here. -/
def PairStepAndAnchor (L_k : ℕ → ℕ) (L_pos : ∀ k, 0 < L_k k) (a_k β_k z_k : ℕ → ℝ) (r c0 : ℝ) :
    Prop :=
  (∀ᶠ k in Filter.atTop, c0 ≤ z_k k ^ 2 * YMSpec.V3Content.latticeCov 2 (L_k k) (L_pos k) (β_k k)
      (continuumToLattice (L_k k) (a_k k) 0)
      (continuumToLattice (L_k k) (a_k k) (euclideanTimePoint 1))) ∧
  ∀ x x' : Spacetime4D, x ≠ x' → ∃ (D : ℝ) (k₀ : ℕ), 0 ≤ D ∧ ∀ k, k₀ ≤ k →
    |z_k (k + 1) ^ 2 * YMSpec.V3Content.latticeCov 2 (L_k (k + 1)) (L_pos (k + 1)) (β_k (k + 1))
        (continuumToLattice (L_k (k + 1)) (a_k (k + 1)) x)
        (continuumToLattice (L_k (k + 1)) (a_k (k + 1)) x') -
      z_k k ^ 2 * YMSpec.V3Content.latticeCov 2 (L_k k) (L_pos k) (β_k k)
        (continuumToLattice (L_k k) (a_k k) x) (continuumToLattice (L_k k) (a_k k) x')| ≤ D * r ^ k

/-- Schedule data with label type `Unit` (MAP §1 convention): the pair conjunct of
`lat_nonGaussian_actionObs` together with the `n = 2` instance of `dyadic_step_bound` is exactly
`PairStepAndAnchor`, when `latObs` is the affine density and `c_k` is the site-0 Wilson mean. -/
theorem pairStepAndAnchor_iff (L_k : ℕ → ℕ) (L_pos : ∀ k, 0 < L_k k) (a_k β_k z_k c_k : ℕ → ℝ)
    (r c0 : ℝ) (latObs : (k : ℕ) → Unit → LatticeSite (L_k k) → LatticeConfig 2 (L_k k) → ℝ)
    (hobs : ∀ k y U, latObs k () y U = z_k k * (localWilsonDensity 2 (L_k k) U y - c_k k))
    (hc : ∀ k, c_k k = @wilsonExpectation 2 (L_k k) ⟨(L_pos k).ne'⟩ (β_k k)
      (fun U => localWilsonDensity 2 (L_k k) U 0)) :
    ((∀ᶠ k in Filter.atTop, c0 ≤ connectedTwoPoint
        (YMSpec.wilsonSchwingerApprox 2 (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k)) () 1) ∧
      ∀ (ops : Fin 2 → Unit) (xs : Fin 2 → Spacetime4D), Function.Injective xs →
        ∃ (D_cfg : ℝ) (k₀ : ℕ), 0 ≤ D_cfg ∧ ∀ (k : ℕ), k₀ ≤ k →
          let S := fun j => YMSpec.wilsonSchwingerApprox 2 (L_k j) (L_pos j) (a_k j) (β_k j) (latObs j) 2 ops xs
          |S (k + 1) - S k| ≤ D_cfg * r ^ k) ↔
      PairStepAndAnchor L_k L_pos a_k β_k z_k r c0 := by
  have hu : ∀ k (o : Unit) y U,
      latObs k o y U = z_k k * (localWilsonDensity 2 (L_k k) U y - c_k k) := by
    intro k o
    cases o
    exact hobs k
  have hS : ∀ k (ops : Fin 2 → Unit) (xs : Fin 2 → Spacetime4D),
      YMSpec.wilsonSchwingerApprox 2 (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k) 2 ops xs =
        z_k k ^ 2 * YMSpec.V3Content.latticeCov 2 (L_k k) (L_pos k) (β_k k)
          (continuumToLattice (L_k k) (a_k k) (xs 0)) (continuumToLattice (L_k k) (a_k k) (xs 1)) :=
    fun k ops xs => approx_two_eq_cov (L_pos k) (a_k k) (β_k k) (z_k k) (c_k k) (latObs k) ops xs
      (hu k (ops 0)) (hu k (ops 1)) (hc k)
  have hP : ∀ k (x x' : Spacetime4D),
      YMSpec.wilsonSchwingerApprox 2 (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k) 2 ![(), ()] ![x, x'] =
        z_k k ^ 2 * YMSpec.V3Content.latticeCov 2 (L_k k) (L_pos k) (β_k k)
          (continuumToLattice (L_k k) (a_k k) x) (continuumToLattice (L_k k) (a_k k) x') :=
    fun k x x' => hS k ![(), ()] ![x, x']
  have hO : ∀ k (x : Spacetime4D),
      YMSpec.wilsonSchwingerApprox 2 (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k) 1 ![()] ![x] = 0 :=
    fun k x => approx_one_eq_zero (L_pos k) (a_k k) (β_k k) (z_k k) (c_k k) (latObs k) ![()] ![x]
      (hobs k) (hc k)
  have hT : ∀ k, connectedTwoPoint
      (YMSpec.wilsonSchwingerApprox 2 (L_k k) (L_pos k) (a_k k) (β_k k) (latObs k)) () 1 =
        z_k k ^ 2 * YMSpec.V3Content.latticeCov 2 (L_k k) (L_pos k) (β_k k)
          (continuumToLattice (L_k k) (a_k k) 0)
          (continuumToLattice (L_k k) (a_k k) (euclideanTimePoint 1)) := by
    intro k
    have e2 := hP k 0 (euclideanTimePoint 1)
    have e0 := hO k 0
    have e1 := hO k (euclideanTimePoint 1)
    unfold connectedTwoPoint connectedPair
    rw [e2, e0, e1, mul_zero, sub_zero]
  constructor
  · rintro ⟨hA, hB⟩
    unfold PairStepAndAnchor
    refine ⟨?_, fun x x' hne => ?_⟩
    · filter_upwards [hA] with k hk
      rwa [hT k] at hk
    · obtain ⟨Dc, k₀, hD, hs⟩ := hB ![(), ()] ![x, x'] (YMSpec.V3Content.pair_injective hne)
      refine ⟨Dc, k₀, hD, fun k hk => ?_⟩
      have h := hs k hk
      dsimp only at h
      rwa [hP, hP] at h
  · intro h
    unfold PairStepAndAnchor at h
    obtain ⟨hA, hB⟩ := h
    refine ⟨?_, fun ops xs hxs => ?_⟩
    · filter_upwards [hA] with k hk
      rwa [hT k]
    · have hne : xs 0 ≠ xs 1 := fun h => absurd (hxs h) (by decide)
      obtain ⟨Dc, k₀, hD, hs⟩ := hB (xs 0) (xs 1) hne
      refine ⟨Dc, k₀, hD, fun k hk => ?_⟩
      dsimp only
      rw [hS, hS]
      exact hs k hk

/-- Necessity on the actual target structure: every `ContinuumSchwingerData 2` whose centring `c_k` is
the site-0 Wilson mean satisfies `PairStepAndAnchor` with its own `L_k, a_k, β_k, z_k, r_step, c0`. It
uses only the `n = 2` instance of `dyadic_step_bound` at `![actionObs, actionObs]` and the pair
conjunct of `lat_nonGaussian_actionObs`. -/
-- PORT: the source takes `D : YMSpec.ContinuumSchwingerData 2`; `ContinuumSchwingerPairData` has only the fields the
-- proof uses, so this asks for less data.
theorem pairStepAndAnchor_of_data (D : YMSpec.ContinuumSchwingerPairData 2)
    (hc : ∀ k, D.c_k k = @wilsonExpectation 2 (D.L_k k) ⟨(D.L_pos k).ne'⟩ (D.β_k k)
      (fun U => localWilsonDensity 2 (D.L_k k) U 0)) :
    PairStepAndAnchor D.L_k D.L_pos D.a_k D.β_k D.z_k D.r_step D.c0 := by
  have hP : ∀ k (x x' : Spacetime4D),
      YMSpec.wilsonSchwingerApprox 2 (D.L_k k) (D.L_pos k) (D.a_k k) (D.β_k k) (D.latObs k) 2
          ![D.actionObs, D.actionObs] ![x, x'] =
        D.z_k k ^ 2 * YMSpec.V3Content.latticeCov 2 (D.L_k k) (D.L_pos k) (D.β_k k)
          (continuumToLattice (D.L_k k) (D.a_k k) x) (continuumToLattice (D.L_k k) (D.a_k k) x') :=
    fun k x x' => approx_two_eq_cov (D.L_pos k) (D.a_k k) (D.β_k k) (D.z_k k) (D.c_k k) (D.latObs k)
      ![D.actionObs, D.actionObs] ![x, x'] (D.actionObs_latObs k) (D.actionObs_latObs k) (hc k)
  have hO : ∀ k (x : Spacetime4D),
      YMSpec.wilsonSchwingerApprox 2 (D.L_k k) (D.L_pos k) (D.a_k k) (D.β_k k) (D.latObs k) 1
        ![D.actionObs] ![x] = 0 :=
    fun k x => approx_one_eq_zero (D.L_pos k) (D.a_k k) (D.β_k k) (D.z_k k) (D.c_k k) (D.latObs k)
      ![D.actionObs] ![x] (D.actionObs_latObs k) (hc k)
  unfold PairStepAndAnchor
  refine ⟨?_, fun x x' hne => ?_⟩
  · -- PORT: the source uses the first conjunct of `lat_nonGaussian_actionObs`, here the field `lat_pair_actionObs`
    filter_upwards [D.lat_pair_actionObs] with k h1
    unfold connectedTwoPoint connectedPair at h1
    rwa [hP, hO, hO, mul_zero, sub_zero] at h1
  · obtain ⟨Dc, k₀, hD, hs⟩ := D.dyadic_step_bound 2 ![D.actionObs, D.actionObs] ![x, x']
      (YMSpec.V3Content.pair_injective hne)
    refine ⟨Dc, k₀, hD, fun k hk => ?_⟩
    have h := hs k hk
    dsimp only at h
    rwa [hP, hP] at h

end YMCentre.Continuum.PairStep
