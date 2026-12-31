import Vendor.Whole.Dec28.LandenJoin.LandenJoin
import Vendor.Whole.Dec29.KerrPhase.KerrPhase
import Vendor.Whole.Dec29.TorsionBounce.TorsionBounce
import Vendor.Whole.Dec29.KerrClog.KerrClog
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.WeakCouplingNegControls
import Vendor.Whole.Dec26.LongWaveFricke.LongWaveFricke
import Vendor.Whole.Dec24.PlaneJoins.HoleStep
import Vendor.Whole.Dec30.ConfinedPeak.ConfinedPeak
import Vendor.Whole.Dec30.HalfBoost.HalfBoost
import Vendor.Whole.Dec30.HotHole.HotHole
import Vendor.Whole.Dec22.HolePlacement.HolePlacement
import Vendor.Whole.Dec28.TrialityJoin.TrialityJoin
import Vendor.Whole.Dec26.RootInputs.BornIsRamanujan

/-!
# One hole, read in nine folders

Tom, 2026-12-30: "a lot of stuff not connected", "we have like 2-3 things of math that are the same thing". Each theorem here
says that an object of one folder is an object of another, and carries a result across. None of these folders used the other
before (the statement graph `dag/graph.jsonl` of 2026-12-30 20:15).

* `landen_horizons`: Landen's transform (`RH.LandenJoin`, the 2-isogeny of Legendre curves) of a Kerr hole's horizon ratio
  `r₋/r₊` is `(a/M)²`, the square of its twist share.
* `angle_eq_kturn`, `bounce_density_cosh`: Popławski's bounce angle (`RH.TorsionBounce`) is the clog's Kerr turn
  (`RH.KerrClog.kturn`) at unit pull, run through the rapidity `−arsinh(3t/2√Δ)`; the bounce density is `ρ* sech²` of it.
* `latMasslessDisp_unit`, `lattice_softest_lt`: the clog's pull (`RH.KerrClog.pull`) is the energy of the softest mode of the
  free massless lattice field of Seth's negative controls (`YMCentre.Unrestricted.latMasslessDisp`).
* `longBench_touch_eq_boostMat`: LongWaveFricke's vacuum boost over one touch is the boost of PlaneJoins' Kneser step at `√p`.
* `loopMass_eq`, `confined_iff_boost_lt_half`, `confined_until_of_halfBoost`: ConfinedPeak and HalfBoost define the same
  Polyakov loop, and ConfinedPeak's `confined_until` follows from HalfBoost's `no_confined_well_iff`: confinement lasts
  exactly while the Kerr inner boost share is below ½.
* `pressure_rung`, `eos_pos_iff_boost`: HotHole's AdS₅ plasma is HalfBoost's hole; its pressure is `−6` times HalfBoost's free
  energy, positive exactly past the half-boost threshold.
* `holeBand_logLength_rap`: OpenAI's band log-length (`RH.HolePlacement`) is twice the Kerr rapidity (`RH.KerrPhase.rap`).
* `symCubeLift_of_rp`: the triality input of `RH.TrialityJoin` is the `k = 3` case of `RH.ColeyProblems.symPowBorn_of_rp`.
-/

open Real

namespace RH.TreeStitch.HoleJoins

/-! ## Landen's transform of the horizons -/

/-- **Landen's transform of the horizon ratio is the twist share squared**: `landen (r₋/r₊) = 4r₋r₊/(r₊ + r₋)² = (a/M)²`. -/
theorem landen_horizons {M a : ℝ} (h : a ≤ M) (ha : 0 ≤ a) (hM : 0 < M) :
    RH.LandenJoin.landen (RH.KerrComplexTime.rm M a / RH.KerrComplexTime.rp M a) = (a / M) ^ 2 := by
  have hD : 0 ≤ RH.KerrComplexTime.D M a := Real.sqrt_nonneg _
  have hp : 0 < RH.KerrComplexTime.rp M a := by unfold RH.KerrComplexTime.rp; linarith
  have hs := RH.KerrComplexTime.rp_add_rm (M := M) (a := a)
  have hm := RH.KerrComplexTime.rp_mul_rm h ha
  have h1 : 1 + RH.KerrComplexTime.rm M a / RH.KerrComplexTime.rp M a = 2 * M / RH.KerrComplexTime.rp M a := by
    field_simp; linarith
  have h2 : RH.LandenJoin.landen (RH.KerrComplexTime.rm M a / RH.KerrComplexTime.rp M a) =
      RH.KerrComplexTime.rp M a * RH.KerrComplexTime.rm M a / M ^ 2 := by
    unfold RH.LandenJoin.landen; rw [h1]; field_simp; ring
  rw [h2, hm, div_pow]

/-! ## The bounce is the clog's turn -/

/-- **Popławski's bounce angle is the clog's Kerr turn** at unit pull, at rapidity `−arsinh(3t/(2√Δ))`. -/
theorem angle_eq_kturn (Δ t : ℝ) :
    RH.TorsionBounce.angle Δ t = RH.KerrClog.kturn 1 (-Real.arsinh (3 * t / (2 * Real.sqrt Δ))) := by
  simp only [RH.TorsionBounce.angle, RH.KerrClog.kturn, WickAngle.gd, one_mul, Real.sinh_neg, Real.sinh_arsinh,
    Real.arctan_neg]
  ring

/-- **The bounce density as a Kerr phase**: `M/vol = ρ* · sech²(arsinh(3t/(2√Δ)))`, from `density_eq_sin_sq` through the clog's
`sin_kturn`. -/
theorem bounce_density_cosh {G M S : ℝ} (hG : 0 < G) (hM : 0 < M) (hS : 0 < S) (t : ℝ) :
    M / RH.TorsionBounce.vol G M S t = RH.RapidityFreeze.rhoStar G (RH.TorsionBounce.cell G M S) *
      (Real.cosh (Real.arsinh (3 * t / (2 * Real.sqrt (RH.TorsionBounce.cell G M S)))))⁻¹ ^ 2 := by
  rw [RH.TorsionBounce.density_eq_sin_sq hG hM hS t, angle_eq_kturn, RH.KerrClog.sin_kturn, one_mul, Real.cosh_neg]

/-! ## The clog's pull is the softest lattice mode -/

/-- **The clog's pull is the softest massless lattice mode**: Seth's lattice dispersion at momentum `(1, 0, 0)` on side `L₀`
is `2 arsinh(sin(π/2L₀))`, the clog's `pull L₀`. -/
theorem latMasslessDisp_unit {L₀ : ℕ} (hL : 1 ≤ L₀) :
    YMCentre.Unrestricted.latMasslessDisp L₀ ![1, 0, 0] = RH.KerrClog.pull (L₀ : ℝ) := by
  have hL' : (1 : ℝ) ≤ L₀ := by exact_mod_cast hL
  have hs : 0 ≤ Real.sin (Real.pi / (2 * L₀)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  unfold YMCentre.Unrestricted.latMasslessDisp RH.KerrClog.pull
  simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs, abs_of_nonneg hs]

/-- **The softest lattice mode is softer than the continuum's** `π/L₀`, from the clog's `pull_lt`. -/
theorem lattice_softest_lt {L₀ : ℕ} (hL : 1 ≤ L₀) :
    YMCentre.Unrestricted.latMasslessDisp L₀ ![1, 0, 0] < Real.pi / L₀ := by
  rw [latMasslessDisp_unit hL]; exact RH.KerrClog.pull_lt (by exact_mod_cast hL)

/-! ## Fricke's touch is Kneser's boost -/

/-- **The vacuum's boost over one touch is the Kneser step's boost at `√p`.** -/
theorem longBench_touch_eq_boostMat {p : ℝ} (hp : 1 < p) :
    RH.LongWaveFricke.longBench (2 * RH.TouchStep.touch (p + 1)) = RH.PlaneJoins.boostMat (Real.sqrt p) := by
  rw [RH.LongWaveFricke.longBench_touch hp, RH.PlaneJoins.boostMat, one_div]

/-! ## One Polyakov loop -/

/-- **ConfinedPeak's and HalfBoost's Polyakov loops are one**: the loop at `s` is the loop on rung `4s`. -/
theorem loopMass_eq (s : ℝ) : RH.ConfinedPeak.loopMass s = RH.HalfBoost.loopMass (4 * s) := rfl

/-- **Confined exactly while the inner boost share is below ½.** -/
theorem confined_iff_boost_lt_half {s B : ℝ} (hs : 1 / 2 < s) (hB : 0 < B) :
    IsLocalMin (RH.Hysteresis.landau (RH.ConfinedPeak.loopMass s) B) 0 ↔ RH.HalfBoost.boost (4 * s) < 1 / 2 := by
  rw [RH.ConfinedPeak.confined_until hB (by linarith)]
  have h := RH.HalfBoost.half_le_boost_iff (D := 4 * s) (by linarith)
  constructor
  · intro hs1; by_contra hc; have := h.1 (not_lt.1 hc); linarith
  · intro hb; by_contra hc; exact absurd (h.2 (by linarith [not_lt.1 hc])) (not_le.2 hb)

/-- **ConfinedPeak's `confined_until` from HalfBoost's `no_confined_well_iff`**, through `loopMass_eq`: on `s > ½` the two
theorems are one. -/
theorem confined_until_of_halfBoost {s B : ℝ} (hs : 1 / 2 < s) (hB : 0 < B) :
    IsLocalMin (RH.Hysteresis.landau (RH.ConfinedPeak.loopMass s) B) 0 ↔ s < 1 := by
  have h := RH.HalfBoost.no_confined_well_iff (D := 4 * s) (by linarith) hB
  rw [← loopMass_eq] at h
  constructor
  · intro hc; by_contra h'; exact (h.2 (by linarith [not_lt.1 h'])) hc
  · intro hlt; by_contra hc; have := h.1 hc; linarith

/-! ## The hot plasma is the half-boost hole -/

/-- **HotHole's pressure on rung `D` is `−6` times HalfBoost's free energy.** -/
theorem pressure_rung (D : ℝ) :
    RH.HotHole.pressure 4 ((2 : ℝ) ^ (D / 4 - 1)) = -(6 * RH.HalfBoost.holeF D) := by
  rw [RH.HalfBoost.holeF_eq]; unfold RH.HotHole.pressure; ring

/-- **The plasma's pressure is positive exactly past the half-boost threshold.** -/
theorem eos_pos_iff_boost {D : ℝ} (hD : 2 < D) :
    0 < RH.HotHole.eos 4 ((2 : ℝ) ^ (D / 4 - 1)) ↔ 1 / 2 < RH.HalfBoost.boost D := by
  rw [RH.HotHole.eos_pos_iff (by norm_num) (by positivity), RH.HalfBoost.half_lt_boost_iff hD]
  constructor
  · intro h; by_contra h'
    have : (2 : ℝ) ^ (D / 4 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [not_lt.1 h'])
    linarith
  · intro h; exact Real.one_lt_rpow (by norm_num) (by linarith)

/-! ## OpenAI's band is twice the rapidity -/

/-- **OpenAI's band log-length is twice the Kerr rapidity of rung `q + 1`.** -/
theorem holeBand_logLength_rap {q : ℝ} (hq : 1 < q) :
    (RH.HolePlacement.holeBand q hq).logLength = 2 * RH.KerrPhase.rap ((q + 1) / 4) (Real.sqrt q / 2) := by
  have h := RH.KerrPhase.foldKerr_rap (D := q + 1) (by linarith)
  rw [show q + 1 - 1 = q by ring] at h
  rw [h, (RH.HolePlacement.holeBand_logLength hq).1]; ring

/-! ## The triality input under Ramanujan–Petersson -/

/-- **The symmetric-cube input of `RH.TrialityJoin` from Ramanujan–Petersson**: it is `SymPowBorn 3`. -/
theorem symCubeLift_of_rp (h : RH.GravityLaw.WaveRamanujan.RamanujanPetersson) : RH.TrialityJoin.SymCubeLift :=
  RH.ColeyProblems.symPowBorn_of_rp h 3

end RH.TreeStitch.HoleJoins

#print axioms RH.TreeStitch.HoleJoins.landen_horizons
#print axioms RH.TreeStitch.HoleJoins.angle_eq_kturn
#print axioms RH.TreeStitch.HoleJoins.bounce_density_cosh
#print axioms RH.TreeStitch.HoleJoins.latMasslessDisp_unit
#print axioms RH.TreeStitch.HoleJoins.lattice_softest_lt
#print axioms RH.TreeStitch.HoleJoins.longBench_touch_eq_boostMat
#print axioms RH.TreeStitch.HoleJoins.loopMass_eq
#print axioms RH.TreeStitch.HoleJoins.confined_iff_boost_lt_half
#print axioms RH.TreeStitch.HoleJoins.confined_until_of_halfBoost
#print axioms RH.TreeStitch.HoleJoins.pressure_rung
#print axioms RH.TreeStitch.HoleJoins.eos_pos_iff_boost
#print axioms RH.TreeStitch.HoleJoins.holeBand_logLength_rap
#print axioms RH.TreeStitch.HoleJoins.symCubeLift_of_rp
