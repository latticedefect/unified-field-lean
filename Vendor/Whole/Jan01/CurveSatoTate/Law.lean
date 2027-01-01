import Vendor.Whole.Jan01.CurveSatoTate.Tail
import Vendor.Whole.Jan01.DeepCentre.CentreJoin
import OAI.NumberTheory.BSD.RADCOM.Join.Part01
import OAI.NumberTheory.BSD.RADCOM.Join.Part09
import OAI.NumberTheory.BSD.RADCOM.Join.Part14
import OAI.NumberTheory.BSD.RADCOM.Join.Part15
import OAI.NumberTheory.BSD.RADCOM.C07.D.Stage
import OAI.NumberTheory.BSD.RADCOM.C06.Stage
import OAI.NumberTheory.BSD.RADCOM.C04.Join.Construction
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.ColorCurve
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Atlas
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model

/-!
# CurveSatoTate.Law: the Frobenius law of every elliptic curve over ℚ, and Birch and Swinnerton-Dyer's product at the centre

OpenAI's proof of the rank statement of Birch and Swinnerton-Dyer (compiled here, 14,697 modules, `RH.DensityFunctional.weakBSD_rat`)
passes through a law it never states on its own: for every elliptic curve, in the stage `C07.Stage.build` of its spine
(`Ports/OpenaiErh/OAI/NumberTheory/BSD/RADCOM/Hub/Spine.lean`, `lowerShort`), the Frobenius phases at the good primes, unit quaternions
with real part `a_p/(2√p)`, are equidistributed in log windows for Haar measure on the closed group they generate, and that group is
full. Here it is taken out, and the tree's open statement that waited for it is closed.

* **`curve_law`**: for every short integral curve, a system of Frobenius phases with `G.Full`, `R.Haar`, `R.Trace E.tr`. The proof is the
  first ten lines of OpenAI's `Spine.lowerShort`, with their proved stages `Join.EvalTheory`, `Join.Tower.Existence`,
  `Join.C04.Construction`, `Join.C06.Stage`, `Join.C07.Stage`.
* **`frobenius_law`**: for every elliptic curve `E` over ℚ and every continuous `φ`, `Σ_{n < log p ≤ n+1} (log p/p) φ(a_p/(2√p))` tends
  to the Haar mean of `φ(re g)` over a full group.
* **`second_moment`**: `Σ_{n < log p ≤ n+1} (log p/p)(a_p²/p − 1) → 0`: the mean of `a_p²/p` is `1`, the prime number theorem for
  `L(Sym² E, s)` in log windows.
* **`symSquarePNT`**: `RH.DeepCentre.Centre.SymSquarePNT E` for every `E`, no hypothesis (it was named "not in the tree").
* **`deepRHCentre_iff_conrad`**: Birch and Swinnerton-Dyer's original asymptotic `∏_{p ≤ x} N_p/p ~ C (log x)^r` holds, with `r` the
  rank, exactly when `Σ_{n ≤ x} Λ_E(n)/√n = o(√x log x)`, for every curve, with no other hypothesis; **`deepRHCentre_of_moments`**: it
  follows from the curve's sub-Gaussian moments alone; **`squares_converge`**: the prime squares past `√x` converge.

What it does not give: that the group is all of `SU(2)` (for curves with complex multiplication it is not), so not the Sato–Tate law as
usually stated; and not the asymptotic itself, which stays Conrad's condition for the curve.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveSatoTate

open Filter Topology Set WeierstrassCurve
open scoped Quaternion
open OAI.NumberTheory.BSD.RADCOM

/-- **OpenAI's Frobenius law for a short integral curve**: full group, Haar law in log windows, traces `a_p`. -/
theorem curve_law (E : Curve) :
    ∃ (B : EvalBase.{1}) (G : QGroup) (R : Rotation B G), G.Full ∧ R.Haar ∧ R.Trace E.tr := by
  classical
  have : EvalTheory := Join.EvalTheory
  have : Tower.Existence := Join.Tower.Existence
  have : C04.Construction := Join.C04.Construction
  have : C06.Stage := Join.C06.Stage
  have : C07.Stage := Join.C07.Stage
  obtain ⟨T, rfl, _, _, ⟨_⟩⟩ := Tower.exists_tower E
  let s : Finset Curve := {T.E, Curve.aux}
  have mem (h : Color) : h.curve T.E ∈ s := by cases h <;> simp [s]
  obtain ⟨P, W, _, _, _, _, _, _, _, -, sep, packet⟩ := C04.Construction.simultaneous s ⟨_, mem .E⟩
  obtain ⟨⟨Y, hY, tag⟩, K, hK, supply⟩ := C06.Stage.build T W P sep (fun h => packet _ (mem h))
  have primes := fun h => (packet _ (mem h)).1
  have input : C07.Input P Y K := ⟨primes, hY, tag, hK, supply⟩
  obtain ⟨G, R, _, hG, haar, trc, -⟩ := C07.Stage.build input
  exact ⟨_, G, R, hG, haar, trc⟩

/-- Every elliptic curve over ℚ has a short integral model (as OpenAI's `reduce_short`, which is private to its module). -/
theorem exists_short_model (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : Curve) (c : VariableChange ℚ), c • E = W.weier ℚ := by
  obtain ⟨W, ⟨h1, h2, h3, hd⟩, c, hc⟩ := OAI.NumberTheory.RankCircuits.HW.exists_short E
  have he : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
    simp [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
    ring
  let W' : Curve := ⟨W.a₄, W.a₆, fun h => hd (by rw [he, h, mul_zero])⟩
  have hW : W = W'.integral := by
    ext <;> first | assumption | rfl
  refine ⟨W', c, ?_⟩
  rw [hc, hW]
  rfl

/-- The short model's traces are the curve's own, `a_p = p + 1 − #E(𝔽_p)`, at all but finitely many primes; in the tree's coefficient
`c_p = a_p/√p` (`RH.DeepCentre.Centre.coefE`). -/
theorem eventually_coef (E : WeierstrassCurve ℚ) [E.IsElliptic] {W : Curve} {c : VariableChange ℚ} (hc : c • E = W.weier ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, (W.tr p : ℝ) ^ 2 / p.val - 1 = RH.DeepCentre.Centre.coefE E p.val ^ 2 - 1 := by
  obtain ⟨A, -, hA⟩ := OAI.NumberTheory.RankCircuits.XL.Reef.Pier.exists_atlas E
  filter_upwards [C09.eventually_trace c hc hA] with p hp
  have hpair := RH.CurveExplicit.pair_eq_atlas E A hA p
  have h1 : (RH.CurveExplicit.pairN E p.val).1 = A.trace p := by
    rw [RH.CurveExplicit.pairN_prime E p.property]
    exact congrArg Prod.fst hpair
  rw [RH.DeepCentre.Centre.coefE_prime E p.property, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), h1, hp]

/-- **The Frobenius law of every elliptic curve over ℚ**, in log windows, for every continuous function of `a_p/(2√p)`. -/
theorem frobenius_law (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : Curve) (c : VariableChange ℚ) (G : QGroup), c • E = W.weier ℚ ∧ G.Full ∧
      ∀ φ : ℝ → ℝ, Continuous φ →
        Tendsto (fun n : ℝ => ∑ p ∈ logWindow n (Ioc 0 1), pWeight p * φ ((W.tr p : ℝ) / (2 * Real.sqrt p.val)))
          atTop (𝓝 (∫ g : G, φ (g : ℍ).re ∂G.haar)) := by
  obtain ⟨W, c, hc⟩ := exists_short_model E
  obtain ⟨B, G, R, hG, haar, tr⟩ := curve_law W
  exact ⟨W, c, G, hc, hG, fun φ hφ => window_law haar tr hφ⟩

/-- **The second moment of every elliptic curve over ℚ in log windows**: `Σ_{n < log p ≤ n+1} (log p/p)(c_p² − 1) → 0`. -/
theorem second_moment (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Tendsto (fun n : ℝ => ∑ p ∈ logWindow n (Ioc 0 1), pWeight p * (RH.DeepCentre.Centre.coefE E p.val ^ 2 - 1))
      atTop (𝓝 0) := by
  obtain ⟨W, c, hc⟩ := exists_short_model E
  obtain ⟨B, G, R, hG, haar, tr⟩ := curve_law W
  refine (window_square hG haar tr).congr' ?_
  filter_upwards [eventually_logWindow bddBelow_Ioc (eventually_coef E hc)] with n hn
  exact Finset.sum_congr rfl fun p hp => by rw [hn p hp]

/-- **The prime number theorem for the symmetric square of every elliptic curve over ℚ**, in the form
`RH.DeepCentre.Centre.SymSquarePNT`: `Σ_{√N < p ≤ N} (c_p² − 1)/p → 0`. No hypothesis. -/
theorem symSquarePNT (E : WeierstrassCurve ℚ) [E.IsElliptic] : RH.DeepCentre.Centre.SymSquarePNT E := by
  have hx : ∀ p : ℕ, |RH.DeepCentre.Centre.coefE E p ^ 2 - 1| ≤ 3 := fun p => by
    have h := abs_le.1 (RH.DeepCentre.Centre.abs_coefE_le E p)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (RH.DeepCentre.Centre.coefE E p)]
  exact tail_tendsto (fun p => RH.DeepCentre.Centre.coefE E p ^ 2 - 1) hx (second_moment E)

/-- **The prime squares past `√x` converge**, for every curve (to `−½ log 2`, Conrad's `√2`). -/
theorem squares_converge (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ τ : ℝ, Tendsto (RH.DeepCentre.Centre.tailE E) atTop (𝓝 τ) :=
  RH.DeepCentre.Centre.tail_tendsto E (symSquarePNT E)

/-- **Birch and Swinnerton-Dyer's product at the centre is Conrad's condition, for every elliptic curve over ℚ, with no hypothesis**:
`∏_{p ≤ x} N_p/p ~ C (log x)^{rank}` for some `C` iff `Σ_{n ≤ x} Λ_E(n)/√n = o(√x log x)`. -/
theorem deepRHCentre_iff_conrad (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (∃ C : ℝ, RH.DensityFabric.DeepRHCentre (RH.DeepCentre.cE E) (RH.DeepCentre.rank E) C) ↔ RH.DeepCentre.CurvePsiLittleO E :=
  RH.DeepCentre.deepRHCentre_iff E (symSquarePNT E)

/-- **Birch and Swinnerton-Dyer's product at the centre from the curve's sub-Gaussian moments alone.** -/
theorem deepRHCentre_of_moments (E : WeierstrassCurve ℚ) [E.IsElliptic] (h : RH.DeepCentre.CurveSubGaussian E) :
    ∃ C : ℝ, RH.DensityFabric.DeepRHCentre (RH.DeepCentre.cE E) (RH.DeepCentre.rank E) C :=
  RH.DeepCentre.deepRHCentre_of_subGaussian E (symSquarePNT E) h

end RH.CurveSatoTate
