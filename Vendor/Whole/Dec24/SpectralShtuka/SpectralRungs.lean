import Vendor.Whole.Dec24.SpectralShtuka.SpectralDeltaFifty
import Vendor.Whole.Dec13.PhaseIndependence.ShtukaWire

/-!
# SpectralRungs: Beal's branch on Δ, the rank-16 mass gap, the spin circle and the inner horizon

The tree's rank-16 gluing walk of `E8 ⊕ E8` and `D16⁺` has gap `gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))`
(`RH.Rank16Holonomy.massGap_rank16`), Δ's roots sit on the spin circle of rung `p¹¹ + 1` and on the inner horizon of every
rung (`RH.PhaseIndependence.Shtuka.delta_on_spin_circle`, `delta_on_inner_horizon`); all three take `DeligneBound` at every
prime. Each needs it only at the prime itself, so the certificate below 50 and Beal's conjugation branch feed them
(Tom: "keep chasing").

* **One chain at every prime.** For a Satake pair of Δ's normalized coefficient `τ(p)/p⁵` at `p`, conjugation inverts the
  ratio exactly when Deligne holds at `p` (`delta_beal_iff_deligne`), and then the rank-16 gap is at least the Ramanujan
  touch `(1 + p + p² + p³)(p^{11/2} − 1)² > 0` (`gap16_touch_of_beal`).
* **Below 50, unconditionally.** At every prime below 50: Deligne (`deligne_at_lt_fifty`), the gap at least the touch
  (`gap16_touch_lt_fifty`), the whole mass-gap statement of `massGap_rank16` from the walk's spectrum alone
  (`massGap_rank16_lt_fifty`), Δ's roots on the spin circle with `Re s = ½` (`delta_on_spin_circle_lt_fifty`, through the
  per-prime `delta_on_spin_circle_at`) and on the inner horizon of every rung (`delta_on_inner_horizon_lt_fifty`).
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.Rank16Holonomy RH.GluedGenus RH.ShtukaFamily RH.PhaseIndependence Complex ComplexConjugate
open RH.ShtukaRungs (satake satake_facts)
open RH.OpenAIERH.Tensor (kerrRm rungMass rungSpin rung_horizons)

/-! ## 31. One chain at every prime -/

section Chain

/-- **Beal's conjugation branch on Δ is Deligne at `p`.** For a Satake pair `α + β = τ(p)/p⁵`, `αβ = p`, conjugation
inverts `α/β` exactly when `|τ(p)| ≤ 2p^{11/2}`. -/
theorem delta_beal_iff_deligne {p : ℕ} (hp : p.Prime) {α β : ℂ} (hs : α + β = ((tau p : ℝ) / (p : ℝ) ^ 5 : ℝ))
    (hpr : α * β = p) :
    conj (α / β) = (α / β)⁻¹ ↔ |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  rw [conj_inv_ratio_iff_local_rh hp.one_lt hs hpr, deligne_at_iff_local_rh hp]

/-- Deligne at `p` in the square-root form of `gap16_ge_touch`. -/
theorem deligne_sqrt_form {p : ℕ} (h : |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)) :
    |(tau p : ℝ)| ≤ 2 * Real.sqrt ((p : ℝ) ^ 11) := by
  rw [RH.PhaseIndependence.Shtuka.sqrt_pow_eleven]; exact h

/-- **Beal's branch on Δ gives the rank-16 gap at least the Ramanujan touch**: if conjugation inverts Δ's Satake ratio at
`p`, then `gap16 p ≥ (1 + p + p² + p³)(p^{11/2} − 1)² > 0`. -/
theorem gap16_touch_of_beal {p : ℕ} (hp : p.Prime) {α β : ℂ} (hs : α + β = ((tau p : ℝ) / (p : ℝ) ^ 5 : ℝ))
    (hpr : α * β = p) (hc : conj (α / β) = (α / β)⁻¹) :
    (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) ∧
      0 < (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 :=
  gap16_ge_touch p hp.two_le (deligne_sqrt_form ((delta_beal_iff_deligne hp hs hpr).1 hc))

/-- **Δ on the spin circle at one prime**: Deligne at `p` alone gives the conclusion of
`RH.PhaseIndependence.Shtuka.delta_on_spin_circle` at `p`. -/
theorem delta_on_spin_circle_at {p : ℕ} (hp : p.Prime) (hDel : |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)) :
    (∀ x : ℂ, x ^ 2 - (tau p : ℂ) * x + ((p ^ 11 : ℕ) : ℂ) =
      (x - satake (p ^ 11) (deltaAngle p)) * (x - (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)))) ∧
    ‖satake (p ^ 11) (deltaAngle p)‖ = 2 * rungSpin (((p ^ 11 : ℕ) : ℝ) + 1) ∧
    (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)) = ((p ^ 11 : ℕ) : ℂ) / satake (p ^ 11) (deltaAngle p) ∧
    ∃ s : ℂ, s.re = 1 / 2 ∧ satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s := by
  obtain ⟨h1, h2, h3, h4⟩ := satake_facts (p ^ 11) (Nat.one_lt_pow (by norm_num) hp.one_lt) (deltaAngle p)
  have htouch : (tau p : ℝ) = 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) :=
    (heckeAngle_spec (pow_pos hp.pos 11) (tau_sq_le_of_deligne hDel)).1
  have ht : ((2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) : ℝ) : ℂ) = (tau p : ℂ) := by
    rw [← htouch]; norm_cast
  refine ⟨fun x => ?_, h2, h3, h4⟩
  rw [← ht]
  exact h1 x

end Chain

/-! ## 32. Below 50, unconditionally -/

section BelowFifty

/-- **Deligne at every prime below `50`.** -/
theorem deligne_at_lt_fifty {p : ℕ} (h : p ∈ primesBelowFifty) : |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
  (deligne_at_iff_sq p).2 (tau_sq_le_lt_fifty h)

/-- **Below `50` the rank-16 gap is at least the Ramanujan touch.** -/
theorem gap16_touch_lt_fifty {p : ℕ} (h : p ∈ primesBelowFifty) :
    (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) ∧
      0 < (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 :=
  gap16_ge_touch p (prime_of_mem_primesBelowFifty h).two_le (deligne_sqrt_form (deligne_at_lt_fifty h))

theorem gap16_pos_lt_fifty {p : ℕ} (h : p ∈ primesBelowFifty) : 0 < gap16 p := by
  have h2 := gap16_touch_lt_fifty h
  have : (0 : ℝ) < (gap16 p : ℝ) := lt_of_lt_of_le h2.2 h2.1
  exact_mod_cast this

/-- **The rank-16 mass gap at every prime below `50`**, with no Deligne hypothesis: given the walk's spectrum, the
constants are the unique vacuum, the spectrum is `{0, gap16 p}`, `gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))`,
`691 ∣ gap16 p`, and the gap is at least the Ramanujan touch `(1 + p + p² + p³)(p^{11/2} − 1)² > 0`. -/
theorem massGap_rank16_lt_fifty (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) {p : ℕ}
    (h : p ∈ primesBelowFifty) :
    (ham16 nbrOdd p).mulVec ![1, 1] = 0 ∧
    (∀ w, (ham16 nbrOdd p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 nbrOdd p).mulVec w = E • w → E = 0 ∨ E = gap16 p) ∧
    gap16 p = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p) ∧
    (∃ k : ℤ, gap16 p = 691 * k) ∧
    (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) := by
  have hp := prime_of_mem_primesBelowFifty h
  have hpos := gap16_pos_lt_fifty h
  exact ⟨RH.Rank16Holonomy.ham16_vacuum nbrOdd hCL p hp, RH.Rank16Holonomy.ham16_kernel nbrOdd hCL p hp hpos.ne',
    RH.Rank16Holonomy.ham16_spectrum nbrOdd hCL p hp, N16_sub_mu16 p, RH.Rank16Holonomy.dvd691_gap16 nbrOdd hCL p hp,
    (gap16_touch_lt_fifty h).1⟩

/-- **Below `50`, Δ's roots are on the spin circle of rung `p¹¹ + 1`, with `Re s = ½`.** -/
theorem delta_on_spin_circle_lt_fifty {p : ℕ} (h : p ∈ primesBelowFifty) :
    (∀ x : ℂ, x ^ 2 - (tau p : ℂ) * x + ((p ^ 11 : ℕ) : ℂ) =
      (x - satake (p ^ 11) (deltaAngle p)) * (x - (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)))) ∧
    ‖satake (p ^ 11) (deltaAngle p)‖ = 2 * rungSpin (((p ^ 11 : ℕ) : ℝ) + 1) ∧
    (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)) = ((p ^ 11 : ℕ) : ℂ) / satake (p ^ 11) (deltaAngle p) ∧
    ∃ s : ℂ, s.re = 1 / 2 ∧ satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s :=
  delta_on_spin_circle_at (prime_of_mem_primesBelowFifty h) (deligne_at_lt_fifty h)

/-- **Below `50`, Δ's roots are on the inner horizon of every rung `D ≥ 2`.** -/
theorem delta_on_inner_horizon_lt_fifty {D : ℝ} (hD : 2 ≤ D) {p : ℕ} (h : p ∈ primesBelowFifty) :
    ∃ s : ℂ, s.re = kerrRm (rungMass D) (rungSpin D) ∧
      satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s := by
  rw [(rung_horizons hD).1]
  exact (delta_on_spin_circle_lt_fifty h).2.2.2

end BelowFifty

end RH.SpectralShtuka
