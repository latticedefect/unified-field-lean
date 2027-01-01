import Vendor.Whole.Jan01.OneTheory.CurveRoot
import Vendor.Whole.Dec25.WaveDoors.BandWalk

/-!
# OneTheory.LocalRH: the one statement is the local Riemann hypothesis

`RH.WaveDoors.band_pow_iff_local_rh`: at `q = p^{m+1}` a value `l` is in the band, `l² ≤ 4q`, exactly when every zero of the normalised
local factor `1 − (l/√p^m) p^{−s} + p·p^{−2s}` has real part `½`. So:

* **`root_iff_local_rh`**: a step whose `q` is a prime power is a root of the one statement exactly when the local factor of every state
  above its vacuum satisfies the Riemann hypothesis. For `Δ` (`q = p¹¹`) this is `RH.SpectralShtuka.deligneBound_iff_local_rh`, prime by prime.
* **`curve_local_rh`**: for every elliptic curve over `ℚ` and every prime `p`, every zero of `1 − a_p p^{−s} + p·p^{−2s}` is on `Re s = ½`:
  the local Riemann hypothesis of the curve, from Hasse's bound `a_p² < 4p` (`sq_trace_lt`). At a good prime it is the Euler factor of
  `L(E, s)` at `p`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneTheory

open RH.PastExtremal RH.WaveDoors

/-- **A step at a prime power is a root exactly when every state's local factor satisfies the Riemann hypothesis.** -/
theorem root_iff_local_rh {S : Step} {p m : ℕ} (hp : 1 < p) (hq : S.q = (p : ℝ) ^ (m + 1)) :
    S.Root ↔ ∀ l ∈ S.vals, ∀ s : ℂ, RH.PhotonRenorm.heckePoly (S.hole l / Real.sqrt p ^ m) p s = 0 → s.re = 1 / 2 := by
  unfold Step.Root
  rw [hq]
  exact forall₂_congr fun l _ => band_pow_iff_local_rh hp m

/-- **The local Riemann hypothesis for every elliptic curve over `ℚ` at every prime.** -/
theorem curve_local_rh (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) :
    ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((RH.CurveExplicit.pairN E p).1 : ℝ) p s = 0 → s.re = 1 / 2 :=
  (band_iff_local_rh hp.one_lt).1 (by unfold Band; exact (sq_trace_lt E hp).le)

end RH.OneTheory
