import Vendor.Whole.Dec27.PastExtremal.Root
import Vendor.Whole.Dec26.CurveExplicit.Coefficients
import Vendor.Whole.Jan01.CurveSatoTate.Window

/-!
# OneTheory.CurveRoot: the fourth instance of the one statement, and the root as `SU(2)`

`RH.PastExtremal.root_instances` has the tree's one statement, **every state above the vacuum is in the band** (`Step.Root`), with three
instances: the supersingular networks at every level (proved), the billiard's waves (equivalent to Ramanujan's bound) and the 4D lattice
(equivalent to the uniform mass gap). Here:

* **`curve_strictRoot`**: every elliptic curve over `ℚ` is a fourth instance, strictly, at **every** prime, the bad ones included: the step
  with vacuum `p + 1` and state `a_p` has `a_p² < 4p`. At a good prime this is Hasse's bound, strict because `4p` is not a square; at a bad
  prime `|a_p| ≤ 1`. **`curve_no_horizon`**: so the hole of every Frobenius, of mass `a_p/4` and spin `√p/2`, has no horizon, while the
  vacuum's has two (`Step.vacuum_two_horizons`; the handle of `RH.SpinningTop.handle_is_kerr`, horizons `p/2` and `½`).
* **`band_iff_link`**, **`root_iff_links`**: the band is `SU(2)`. A value `l` is in the band at `q > 0` exactly when `l = 2√q · re g` for a
  unit quaternion `g`, the trace of an `SU(2)` link scaled by `√q`; so a step is a root exactly when every state above its vacuum is such a
  trace. **`root_of_trace`**: OpenAI's Frobenius phases (`Rotation.Trace`) make the curve's step a root at every good prime, the same
  fact read off the rank proof.
* **`four_instances`**: the four at once.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneTheory

open Real RH.PastExtremal RH.WaveDoors
open scoped Quaternion

/-! ## The band is `SU(2)` -/

/-- **A value is in the band exactly when it is `2√q` times the real part of a unit quaternion.** -/
theorem band_iff_link {l q : ℝ} (hq : 0 < q) : Band l q ↔ ∃ g : ℍ, ‖g‖ = 1 ∧ 2 * √q * g.re = l := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  have hss : √q ^ 2 = q := Real.sq_sqrt hq.le
  constructor
  · intro h
    set c := l / (2 * √q) with hc
    have hc2 : c ^ 2 ≤ 1 := by
      rw [hc, div_pow, mul_pow, hss, div_le_one (by positivity)]
      unfold Band at h; linarith
    set g : ℍ := ⟨c, √(1 - c ^ 2), 0, 0⟩ with hg
    refine ⟨g, ?_, ?_⟩
    · have hn : ‖g‖ * ‖g‖ = 1 := by
        rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', hg]
        dsimp only
        rw [Real.sq_sqrt (by linarith)]
        ring
      nlinarith [norm_nonneg g]
    · show 2 * √q * c = l
      rw [hc]; field_simp
  · rintro ⟨g, hg, rfl⟩
    have hre : g.re ^ 2 ≤ 1 := by
      have h1 : g.re ^ 2 ≤ Quaternion.normSq g := by
        rw [Quaternion.normSq_def']; nlinarith [sq_nonneg g.imI, sq_nonneg g.imJ, sq_nonneg g.imK]
      rw [Quaternion.normSq_eq_norm_mul_self, hg, mul_one] at h1
      exact h1
    unfold Band
    rw [mul_pow, mul_pow, hss]
    nlinarith

/-- **A step is a root exactly when every state above its vacuum is the trace of an `SU(2)` link, scaled by `√q`.** -/
theorem root_iff_links {S : Step} (hq : 0 < S.q) :
    S.Root ↔ ∀ l ∈ S.vals, ∃ g : ℍ, ‖g‖ = 1 ∧ 2 * √S.q * g.re = S.hole l :=
  forall₂_congr fun _ _ => band_iff_link hq

/-! ## Every elliptic curve is a strict root at every prime -/

/-- The step of an elliptic curve at a prime `p`: vacuum `p + 1`, the one state `a_p` (the trace of Mathlib's local polynomial). -/
def curveStep (E : WeierstrassCurve ℚ) (p : ℕ) : Step := ⟨p, p + 1, {((RH.CurveExplicit.pairN E p).1 : ℝ)}⟩

theorem curveStep_hole (E : WeierstrassCurve ℚ) (p : ℕ) (l : ℝ) : (curveStep E p).hole l = l := by
  have h : ((p : ℝ) + 1) ≠ 0 := by positivity
  simp only [Step.hole, curveStep]
  field_simp

/-- **`a_p² < 4p` at every prime**: Hasse's bound, strict because `4p` is not a square, and `|a_p| ≤ 1` at a bad prime. -/
theorem sq_trace_lt (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) :
    ((RH.CurveExplicit.pairN E p).1 : ℝ) ^ 2 < 4 * p := by
  set t : ℤ := (RH.CurveExplicit.pairN E p).1 with ht
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rcases RH.CurveExplicit.pairN_cases E hp with ⟨-, hh⟩ | ⟨-, hb⟩
  · have hle : (t : ℝ) ^ 2 ≤ 4 * p := by exact_mod_cast hh
    refine lt_of_le_of_ne hle fun heq => hp.irrational_sqrt ⟨(|t| : ℚ) / 2, ?_⟩
    have h4 : √(4 * (p : ℝ)) = 2 * √p := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have habs : |(t : ℝ)| = 2 * √p := by rw [← h4, ← heq, Real.sqrt_sq_eq_abs]
    push_cast
    rw [habs]
    ring
  · have h1 : |(t : ℝ)| ≤ 1 := by exact_mod_cast hb
    have : (t : ℝ) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (t : ℝ)]
    linarith

/-- **Every elliptic curve over `ℚ` is a strict root at every prime.** -/
theorem curve_strictRoot (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) : (curveStep E p).StrictRoot := by
  rintro l rfl
  rw [curveStep_hole]
  exact sq_trace_lt E hp

theorem curve_root (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) : (curveStep E p).Root :=
  (curve_strictRoot E hp).root

/-- **The hole of every Frobenius has no horizon**: mass `a_p/4`, spin `√p/2`, at every prime. -/
theorem curve_no_horizon (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) (r : ℝ) :
    RH.HeckeHoles.kerrDelta (((RH.CurveExplicit.pairN E p).1 : ℝ) / 4) (√(p : ℝ) / 2) r ≠ 0 := by
  have h := (Step.strictRoot_iff_no_horizon (S := curveStep E p) (by show (0 : ℝ) ≤ (p : ℝ); positivity)).1 (curve_strictRoot E hp) _ rfl r
  rwa [curveStep_hole] at h

/-- **Every Frobenius of a curve is an `SU(2)` link**: `a_p = 2√p · re g` for a unit quaternion `g`, at every prime. -/
theorem curve_links (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) :
    ∃ g : ℍ, ‖g‖ = 1 ∧ 2 * √(p : ℝ) * g.re = (RH.CurveExplicit.pairN E p).1 :=
  (band_iff_link (by exact_mod_cast hp.pos)).1 (sq_trace_lt E hp).le

/-- **OpenAI's Frobenius phases make the step a root**: a trace law `2√p · re(R.h p ω) = a_p` puts `a_p` in the band at every good prime. -/
theorem root_of_trace {B : OAI.NumberTheory.BSD.RADCOM.EvalBase} {G : OAI.NumberTheory.BSD.RADCOM.QGroup}
    {R : OAI.NumberTheory.BSD.RADCOM.Rotation B G} {a : Nat.Primes → ℤ} (tr : R.Trace a) (p : B.good) (ω : B.Ω p) :
    Band (a p) p.val.val :=
  (band_iff_link (by exact_mod_cast p.val.property.pos)).2
    ⟨R.h p ω, OAI.NumberTheory.BSD.RADCOM.QGroup.norm_coe _, tr p ω⟩

open YangMills in
/-- **The one statement with four instances**: the networks at every level and every elliptic curve at every prime are roots (proved); the
billiard's waves are roots exactly when Ramanujan's bound holds; the 4D lattice has a uniform gap exactly when it is a strict root. -/
theorem four_instances :
    (∀ {ι : Type} [Fintype ι] (F : HalfStepFamily ι), F.Ramanujan → (brandtStep F).Root) ∧
    (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime → (curveStep E p).StrictRoot) ∧
    (RH.GravityLaw.WaveRamanujan.RamanujanPetersson ↔
      ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), RH.BilliardBound.HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → (waveStep lam p).Root) ∧
    (∀ (N : ℕ) {β : ℝ}, 0 ≤ β →
      (RH.TransferOperator.UniformGap N β ↔
        ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt q (RH.TransferOperator.transfer N L β))) :=
  ⟨root_instances.1, fun E _ _ hp => curve_strictRoot E hp, root_instances.2.1, root_instances.2.2⟩

end RH.OneTheory
