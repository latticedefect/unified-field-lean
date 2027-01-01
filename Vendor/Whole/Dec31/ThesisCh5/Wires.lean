import Mathlib
import Vendor.Nov01.Ramanujan167
import Vendor.Whole.Dec30.ThesisCh5.Network
import Vendor.Whole.Dec30.ThesisCh5.Hop
import Vendor.Whole.Dec30.OpenEnd.Winding
import Vendor.Whole.Dec14.GapSurvival.GapSurvival
import Vendor.Whole.Dec29.DeuringCount.DeuringClosed
import Vendor.Whole.Dec29.DeuringCount.ClassRelations
import Vendor.Whole.Nov20.LevelJoin.Phi4Cert
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 5 (September text): the wires — the chapter's items stated on the tree's theorems

`dag/plans/2026-12-31_thesis_ch5_ch6_priorities.md` §2: rows of the found-table where a tree theorem already proves the
item. Each theorem here states the chapter's item and is proved by the named tree theorem; none is a new proof.

* **The gap and the critical line** (items 212, 213, 233, 264; with chapter 6's 13, 14, 43, 44, 149): every cuspidal
  eigenvalue of `B₂(167)` lies in `[−2√2, 2√2]` (`RH.ThesisCh5.cusp_in_band`), so the Laplacian `H = 3I − B` has gap at
  least `(√2 − 1)² = 3 − 2√2` above the photon (`cusp_gap`: item 264, `Δ₁₆₇ ≥ (√2 − 1)²`); the Hashimoto roots of
  `1 − λu + 2u²` lie on `|u|² = 1/2` (`Ramanujan167.brandt167_ihara_rh_vendored`: `cusp_ihara_circle`), the network's
  Riemann hypothesis; Ramanujan at any `q` is the winding of `log(1 − au + qu²)` never stopping at 1
  (`OpenEnd.Winding.ramanujan_iff_no_halfway`: `ramanujan_winding`); the gap floor `(√q − 1)²/(q + 1) = 1 − 1/cosh η_q`
  is positive and increasing in `q` (`GapSurvival.gap_floor_eq`, `gap_floor_pos`: `gap_floor`), and at the photon place
  `q = 2` it is `1 − 2√2/3` (`GapSurvival.floor_two`).
* **The class-number side at every level** (items 27, 82): Deuring's count `#{E/𝔽_p : a_E = t} = (p − 1)/2 · H(4p − t²)`
  for every prime `p ≥ 5` (`DeuringCount.deuringCount_proved`), and the weight-2 class relation
  `Σ_t h₂(t, p) H(4p − t²) = −2` (`classRelation_two_proved`): `deuring_every_level`, `class_relation_two`.
* **The golden census** (items 124, 163): the golden sector spans a 2-plane at 167 and is absent at 163, and at 251 it is
  4-dimensional (`LevelJoin.Phi4Cert.goldenSector_167`, `noGolden_163`, `finrank_goldenSector_251`): `golden_census`.
* **The golden pair is the Frobenius-odd sector** (items 66, 261): `RH.ThesisCh5.golden_is_frobenius_odd`
  (`golden_odd`).
* **The hop** (items 209, 219): the photon's hop at `t = 1/q` is `1/(q + 1)`, the critical hopping (`ThesisCh5.hop_photon`),
  and the Bass–Hashimoto pencil splits through the hop (`pencil_split`): `hop_wires`.
-/

namespace RH.ThesisCh5.Wires

open Matrix Real

/-! ## The gap and the critical line -/

/-- **Items 212, 264: the Ramanujan band and the gap `Δ₁₆₇ ≥ (√2 − 1)²`.** Every eigenvalue `λ` of `B₂(167)` on a vector
orthogonal to the masses (the cusp forms) has `|λ| ≤ 2√2`, so `3 − λ ≥ 3 − 2√2 = (√2 − 1)²`: the network's mass gap above
the photon. -/
theorem cusp_gap (v : Fin 15 → ℝ) (lam : ℝ)
    (hv : RH.Thesis.Framework.Brandt.B167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (RH.Thesis.Ramanujan167.mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) :
    |lam| ≤ 2 * √2 ∧ (√2 - 1) ^ 2 ≤ 3 - lam := by
  have h := RH.ThesisCh5.cusp_in_band v lam hv hperp hne
  refine ⟨h, ?_⟩
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have := (abs_le.mp h).2
  nlinarith

/-- **Items 213, 233 (and chapter 6's 14, 43): the Hashimoto roots of every cuspidal mode lie on `|u| = 1/√2`.** -/
theorem cusp_ihara_circle (v : Fin 15 → ℝ) (lam : ℝ)
    (hv : RH.Thesis.Ramanujan167.brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (RH.Thesis.Ramanujan167.mass167 i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (u : ℂ)
    (hu : 2 * u ^ 2 - lam * u + 1 = 0) : Complex.normSq u = 1 / 2 :=
  RH.Thesis.Ramanujan167.brandt167_ihara_rh_vendored v lam hv hperp hne u hu

/-- **Item 233, the winding form**: at any `q`, `a² ≤ 4q` exactly when the winding of `log(1 − au + qu²)` round a circle
that misses its roots never equals 1 (`OpenEnd.Winding.ramanujan_iff_no_halfway`). -/
theorem ramanujan_winding {q a : ℝ} (hq : 0 < q) :
    a ^ 2 ≤ 4 * q ↔ ∀ r : ℝ, 0 < r → (∀ u : ℂ, ‖u‖ = r → (q : ℂ) * u ^ 2 - a * u + 1 ≠ 0) →
      RH.OpenEnd.Winding.wind (RH.OpenEnd.Winding.iharaLog q a) r ≠ 1 :=
  RH.OpenEnd.Winding.ramanujan_iff_no_halfway hq

/-- **Chapter 6 items 13, 149: the gap floor.** `Δ(q) = (√q − 1)²/(q + 1) = 1 − 1/cosh η_q` (`η_q = ½ log q`), positive
for `q ≠ 1`, increasing in `q ≥ 1`; at `q = 2` it is `1 − 2√2/3`, the Eisenstein pole's non-tempered offset. -/
theorem gap_floor :
    (∀ q : ℝ, 0 < q → (√q - 1) ^ 2 / (q + 1) = 1 - 1 / cosh (RH.BoostRotation.rapidity q)) ∧
    (∀ q : ℝ, 0 < q → q ≠ 1 → 0 < 1 - 1 / cosh (RH.BoostRotation.rapidity q)) ∧
    (∀ q q' : ℝ, 1 ≤ q → q < q' → (√q - 1) ^ 2 < (√q' - 1) ^ 2) ∧
    1 - 1 / cosh (RH.BoostRotation.rapidity 2) = 1 - 2 * √2 / 3 := by
  refine ⟨fun q hq => RH.GapSurvival.gap_floor_eq hq, fun q hq h1 => RH.GapSurvival.gap_floor_pos hq h1, ?_,
    RH.GapSurvival.floor_two⟩
  intro q q' hq hqq'
  have h1 : 1 ≤ √q := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hq
  have h2 : √q < √q' := Real.sqrt_lt_sqrt (by linarith) hqq'
  exact pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)

/-! ## The class-number side -/

/-- **Item 27 (Eichler–Deuring), item 82: Deuring's count at every prime `p ≥ 5`.** -/
theorem deuring_every_level {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) : RH.WeilES.DeuringCount p :=
  RH.DeuringCount.deuringCount_proved h5

/-- **Item 82: the weight-2 class relation** `Σ_{t² < 4p} h₂(t, p) H(4p − t²) = −2` at every prime `p ≥ 5`. -/
theorem class_relation_two {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) : RH.WeilES.weightedClassSum p 2 = -2 :=
  RH.DeuringCount.classRelation_two_proved h5

/-! ## The golden census and the Frobenius-odd sector -/

open RH.LevelJoin.Phi4Cert in
/-- **Items 124, 163: the golden census.** The golden sector `ker(B² + B − I)` is spanned by two integer vectors at 167,
is zero at 163 (condition C3 of Theorem 1.6.L holds at 167 and fails at 163), and is 4-dimensional at 251. -/
theorem golden_census :
    GoldenSectorSpan RH.FillM8.c167.B V167 ∧ NoGolden RH.FillM8.c163.B ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (goldR RH.FillM8.c251.B))) = 4 :=
  ⟨goldenSector_167, noGolden_163, finrank_goldenSector_251⟩

/-- **Items 66, 261: the golden pair is the Frobenius-odd sector**: `W₁₆₇ = (4 6)(7 8)` negates both golden vectors, on
which `B` is the golden block and `B² + B − I` vanishes. -/
theorem golden_odd :
    (∀ i, RH.Thesis.GoldenFive.gold1 (RH.Thesis.Ramanujan167.frob167 i) = -RH.Thesis.GoldenFive.gold1 i) ∧
      (∀ i, RH.Thesis.GoldenFive.gold2 (RH.Thesis.Ramanujan167.frob167 i) = -RH.Thesis.GoldenFive.gold2 i) ∧
      RH.Thesis.Framework.Brandt.B167 *ᵥ RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold2 ∧
      RH.Thesis.Framework.Brandt.B167 *ᵥ RH.Thesis.GoldenFive.gold2 =
        -RH.Thesis.GoldenFive.gold1 - RH.Thesis.GoldenFive.gold2 ∧
      (RH.Thesis.Framework.Brandt.B167 * RH.Thesis.Framework.Brandt.B167 + RH.Thesis.Framework.Brandt.B167 - 1) *ᵥ
        RH.Thesis.GoldenFive.gold1 = 0 ∧
      (RH.Thesis.Framework.Brandt.B167 * RH.Thesis.Framework.Brandt.B167 + RH.Thesis.Framework.Brandt.B167 - 1) *ᵥ
        RH.Thesis.GoldenFive.gold2 = 0 :=
  RH.ThesisCh5.golden_is_frobenius_odd

/-! ## The hop -/

/-- **Items 209, 219, 140: the hop.** At `t = 1/q` the hop is `1/(q + 1)`, the critical hopping; and
`(1 + qt²)(1 − a·hop(q, t)) = 1 − at + qt²`, the Bass–Hashimoto factor through the hop. -/
theorem hop_wires :
    (∀ q : ℝ, 0 < q → RH.ThesisCh5.hop q (1 / q) = 1 / (q + 1)) ∧
      ∀ q t a : ℝ, 0 ≤ q → (1 + q * t ^ 2) * (1 - a * RH.ThesisCh5.hop q t) = 1 - a * t + q * t ^ 2 :=
  ⟨fun _ hq => RH.ThesisCh5.hop_photon hq, fun _ _ a hq => RH.ThesisCh5.pencil_split hq a⟩

end RH.ThesisCh5.Wires
