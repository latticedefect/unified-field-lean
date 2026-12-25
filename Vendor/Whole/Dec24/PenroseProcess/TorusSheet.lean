import Vendor.Whole.Dec24.PenroseProcess.StiffnessAreaLaw
import Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin

/-!
# In two dimensions the stiffness of the twist falls with the area, at the string tension

Tom, 2026-12-24: "now bound the stiffness of the sheet". On Seth Schultz's SU(2) lattice torus with `A = (m + 1)(n + 1)` plaquettes
(`YMCentre.Toy2D.torusZ m n β tw`, product Haar measure, the centre element `(−1)^tw` on one plaquette), the record has Migdal's
expansion with and without the twist (`RH.MigdalJoin.migdal_torus`, `migdal_torus_twisted`): `Z[0]/Z_β^A = Σ_k W_k^A` and
`Z[1]/Z_β^A = Σ_k (−1)^k W_k^A`, `W_k = W_k(β/2)` the Wilson ratios of `RH.WilsonLoops`. The pair of the torus under the twist is
`x = (Z[0] + Z[1])/2` (the sector with no flux, the integer spins, `RH.TorusContinuum.hasSum_latticeSO3`) and
`y = (Z[0] − Z[1])/2` (the half-integer spins).

* `torus_flux_bounds`: `Z[0] + Z[1] ≥ 2 Z_β^A`, and `0 ≤ Z[0] − Z[1] ≤ 2 s(A) Z_β^A`, `s` the excited weight of ym_gap's 2D torus.
* **`torus_stiffness_le`**: `0 ≤ pairStiff x y ≤ W₁(β/2)^{A − 1} · s(1)`.
* **`torus_stiffness_le_tension`**: that is `e^{−σ₁ (A − 1)} s(1)` with `σ₁ = RH.WilsonLoops.tension 1 (β/2)`, the string tension of
  the fundamental Wilson loop: the stiffness of the twist falls with the area at the rate of the area law.
* `torus_stiffness_le_spin`: at the bridge coupling of the prime `q`, `β = 2 β*(q)`, the bound is `(a/M)^{A − 1} s(1)` with `a/M` the
  spin of the prime's hole, that is `(4 · irrShare · pairStiff)^{(A − 1)/2} s(1)` by `spin_sq_eq`.

In two dimensions the twisted plaquette is the whole sheet and `A` is the area of the plane, so this is the bound
`pairStiff ≤ K e^{−ρ · area}` with `ρ` the string tension. By `RH.TwoDTransfer.plane_torus` the same integral is a wrapped plane of
the four-dimensional lattice with only that plane's plaquettes in the weight.

What is not here: the four-dimensional lattice with all its plaquettes; there the bound is ym_gap's `VortexDecay.VortexArea`,
open, and `SheetBound.lean` has what holds at every coupling.

On the proof path: where Migdal's expansion holds, the share of `M²` that the Penrose process can mine from the torus's pair is
at most the area law's own factor.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PenroseProcess

open Real RH.BoostRotation RH.ClassGaugeBridge RH.WilsonBessel RH.WilsonEdgeODE RH.WilsonLoops RH.WilsonTorus RH.MigdalJoin
  YangMills.TorusTwoD
open YangMills.ErgoStiffness (pairStiff)

/-- The twisted lattice torus over `Z_β^A`. -/
def torusNorm (β : ℝ) (m n : ℕ) (tw : ZMod 2) : ℝ :=
  YMCentre.Toy2D.torusZ m n β tw / YMCentre.Toy2D.Zβ β ^ ((m + 1) * (n + 1))

theorem area_pos (m n : ℕ) : 1 ≤ (m + 1) * (n + 1) := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n))

/-- **The two flux sectors of the lattice torus**: the sum of the twisted and untwisted tori is at least `2`, and their difference
is between `0` and twice the excited weight. -/
theorem torus_flux_bounds {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    2 ≤ torusNorm β m n 0 + torusNorm β m n 1 ∧ 0 ≤ torusNorm β m n 0 - torusNorm β m n 1 ∧
      torusNorm β m n 0 - torusNorm β m n 1 ≤ 2 * (wilsonWeights (β / 2) (half_pos hβ)).s ((m + 1) * (n + 1)) ∧
      torusNorm β m n 0 = 1 + (wilsonWeights (β / 2) (half_pos hβ)).s ((m + 1) * (n + 1)) := by
  have hA := area_pos m n
  have e0 : torusNorm β m n 0 = (wilsonWeights (β / 2) (half_pos hβ)).Z ((m + 1) * (n + 1)) := migdal_torus hβ m n
  have h0 : HasSum (fun k => (wilsonWeights (β / 2) (half_pos hβ)).a k ^ ((m + 1) * (n + 1))) (torusNorm β m n 0) := by
    rw [e0]; exact ((wilsonWeights (β / 2) (half_pos hβ)).summable_pow hA).hasSum
  have h1 : HasSum (fun k => (-1) ^ k * (wilsonWeights (β / 2) (half_pos hβ)).a k ^ ((m + 1) * (n + 1)))
      (torusNorm β m n 1) := migdal_torus_twisted hβ m n
  have hnn : ∀ k, 0 ≤ (wilsonWeights (β / 2) (half_pos hβ)).a k ^ ((m + 1) * (n + 1)) := fun k =>
    pow_nonneg ((wilsonWeights (β / 2) (half_pos hβ)).nonneg k) _
  have hadd := h0.add h1
  have hsub := h0.sub h1
  have hge : 2 ≤ torusNorm β m n 0 + torusNorm β m n 1 := by
    have h := le_hasSum hadd 0 (fun k _ => by
      rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> nlinarith [hnn k])
    simpa [(wilsonWeights (β / 2) (half_pos hβ)).a_zero, one_add_one_eq_two] using h
  have hd : 0 ≤ torusNorm β m n 0 - torusNorm β m n 1 :=
    hsub.nonneg fun k => by
      rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> nlinarith [hnn k]
  have ez := (wilsonWeights (β / 2) (half_pos hβ)).Z_eq hA
  refine ⟨hge, hd, by linarith, by rw [e0, ez]⟩

/-- **The stiffness of the twist on the lattice torus is at most `W₁(β/2)^{A − 1} · s(1)`.** -/
theorem torus_stiffness_le {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    0 ≤ pairStiff ((YMCentre.Toy2D.torusZ m n β 0 + YMCentre.Toy2D.torusZ m n β 1) / 2)
        ((YMCentre.Toy2D.torusZ m n β 0 - YMCentre.Toy2D.torusZ m n β 1) / 2) ∧
      pairStiff ((YMCentre.Toy2D.torusZ m n β 0 + YMCentre.Toy2D.torusZ m n β 1) / 2)
        ((YMCentre.Toy2D.torusZ m n β 0 - YMCentre.Toy2D.torusZ m n β 1) / 2) ≤
        decayRatio 1 (β / 2) ^ ((m + 1) * (n + 1) - 1) * (wilsonWeights (β / 2) (half_pos hβ)).s 1 := by
  obtain ⟨-, hd, hu, e0⟩ := torus_flux_bounds hβ m n
  have hs := (wilsonWeights (β / 2) (half_pos hβ)).s_nonneg ((m + 1) * (n + 1))
  have hle := (wilsonWeights (β / 2) (half_pos hβ)).s_le (area_pos m n)
  have hc : 0 < YMCentre.Toy2D.Zβ β ^ ((m + 1) * (n + 1)) := pow_pos (YMCentre.Toy2D.Zβ_pos β) _
  have key : pairStiff ((YMCentre.Toy2D.torusZ m n β 0 + YMCentre.Toy2D.torusZ m n β 1) / 2)
      ((YMCentre.Toy2D.torusZ m n β 0 - YMCentre.Toy2D.torusZ m n β 1) / 2) =
      (torusNorm β m n 0 - torusNorm β m n 1) / 2 / torusNorm β m n 0 := by
    have h0 : 0 < torusNorm β m n 0 := by rw [e0]; linarith
    have hZ : 0 < YMCentre.Toy2D.torusZ m n β 0 := by
      have := mul_pos h0 hc
      rwa [torusNorm, div_mul_cancel₀ _ hc.ne'] at this
    unfold pairStiff torusNorm
    rw [show (YMCentre.Toy2D.torusZ m n β 0 + YMCentre.Toy2D.torusZ m n β 1) / 2 +
      (YMCentre.Toy2D.torusZ m n β 0 - YMCentre.Toy2D.torusZ m n β 1) / 2 = YMCentre.Toy2D.torusZ m n β 0 by ring]
    field_simp
  rw [key]
  have h1 : 1 ≤ torusNorm β m n 0 := by rw [e0]; linarith
  have hy : 0 ≤ (torusNorm β m n 0 - torusNorm β m n 1) / 2 := by linarith
  refine ⟨div_nonneg hy (by linarith), ?_⟩
  calc (torusNorm β m n 0 - torusNorm β m n 1) / 2 / torusNorm β m n 0
      ≤ (torusNorm β m n 0 - torusNorm β m n 1) / 2 := div_le_self hy h1
    _ ≤ (wilsonWeights (β / 2) (half_pos hβ)).s ((m + 1) * (n + 1)) := by linarith
    _ ≤ _ := hle

/-- **It falls with the area at the string tension**: `pairStiff ≤ e^{−σ₁ (A − 1)} s(1)`, `σ₁ = tension 1 (β/2)`. -/
theorem torus_stiffness_le_tension {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    pairStiff ((YMCentre.Toy2D.torusZ m n β 0 + YMCentre.Toy2D.torusZ m n β 1) / 2)
        ((YMCentre.Toy2D.torusZ m n β 0 - YMCentre.Toy2D.torusZ m n β 1) / 2) ≤
      exp (-(tension 1 (β / 2) * (((m + 1) * (n + 1) - 1 : ℕ) : ℝ))) * (wilsonWeights (β / 2) (half_pos hβ)).s 1 := by
  have hp := decayRatio_pos 1 (half_pos hβ)
  have e : decayRatio 1 (β / 2) ^ ((m + 1) * (n + 1) - 1) =
      exp (-(tension 1 (β / 2) * (((m + 1) * (n + 1) - 1 : ℕ) : ℝ))) := by
    unfold tension
    rw [neg_mul, neg_neg, mul_comm, ← exp_log hp, ← exp_nat_mul, exp_log hp]
    rw [mul_comm]
  rw [← e]
  exact (torus_stiffness_le hβ m n).2

/-- **At the bridge coupling of the prime `q` the bound is the spin of the prime's hole to the power of the area less one.** -/
theorem torus_stiffness_le_spin {q : ℝ} (hq : 1 < q) (m n : ℕ) :
    pairStiff ((YMCentre.Toy2D.torusZ m n (2 * couplingStar q) 0 + YMCentre.Toy2D.torusZ m n (2 * couplingStar q) 1) / 2)
        ((YMCentre.Toy2D.torusZ m n (2 * couplingStar q) 0 - YMCentre.Toy2D.torusZ m n (2 * couplingStar q) 1) / 2) ≤
      (√q / 2 / ((q + 1) / 4)) ^ ((m + 1) * (n + 1) - 1) *
        (wilsonWeights (2 * couplingStar q / 2) (half_pos (by have := couplingStar_pos hq; positivity))).s 1 := by
  have hpos : 0 < 2 * couplingStar q := by have := couplingStar_pos hq; positivity
  have h := (torus_stiffness_le hpos m n).2
  have e : 2 * couplingStar q / 2 = couplingStar q := by ring
  rw [← wilson_factor_eq_spin hq]
  convert h using 3
  rw [e]

end RH.PenroseProcess
