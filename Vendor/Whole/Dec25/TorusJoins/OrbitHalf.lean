import Vendor.Whole.Dec25.TorusJoins.HoleOrbit

/-!
# The hole of `3` closes up after half its period, and the cycle fixes both ends of its axis

Serves the join C4 of `dag/plans/2026-12-25_big_picture.md` (§5 C): Root II's rotating hole against Root I's trace formula.

**Used by name.**
* `RH.GravityLaw.HoleBilliard.hole_cycle`, `rung_hyp`, `rungPath`, `period`, `pellUnit`, `cycle_ratio`, `cycle_fixes`,
  `HoleTable.rung_omp` (`Vendor/Whole/Dec24/GravityLaw/HoleBilliard.lean`, `HoleTable.lean`).
* `RH.TorusJoins.delta`, `deltaMat`, `pell_three`, `not_primitive_three` (`Vendor/Whole/Dec25/TorusJoins/HoleOrbit.lean`).

**New here.**
* `cycle_fixes_plus`: the cycle of the hole of every prime fixes `+Ω₊` as well as `−Ω₊` (`HoleOrbit.hole_axis` proved only `−Ω₊`):
  both ends of the half circle `|z| = Ω₊` are fixed, so the half circle is the cycle's axis.
* **`half_period_three`**: under `δ = (7, −2; −24, 7)`, the square root of the cycle of `3` (`not_primitive_three`), the path of
  the hole of `3` comes back after **half** the period: `dist (δ • z(t)) (z(t + ℓ(3)/2)) → 0` for every starting point `Z₀`.
  Two independent check files proved this on 2026-12-25 (`check-TorusJoins-soundness`, `check-TorusJoins-meaning`); it is brought
  here, stated on the tree's `rungPath` and `period`. The number of turns of the cycle at every prime is `OrbitRoot.hole_turns`; a
  closing-up statement for every prime and every root of the cycle is not in the tree.

**Triviality check.** `half_period_three` is not `rung_cycle` restated: its group element is `δ`, not the cycle, and its shift is
`ℓ(3)/2`; the shift is computed from `δ`'s own multiplier `7 + 4√3` at `−Ω₊`, with `(7 + 4√3)² = 97 + 56√3` the unit of `pell_three`.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TorusJoins

open Real Filter RH.GravityLaw RH.GravityLaw.HoleBilliard RH.GravityLaw.HoleTable
open RH.KerrComplexTime (omp)
open scoped Topology

/-- **The cycle fixes the other end `+Ω₊` of its axis too.** -/
theorem cycle_fixes_plus {p : ℕ} (hp : p.Prime) :
    (((pellSol hp).x : ℤ) : ℝ) * omp (((p : ℝ) + 1) / 4) (√p / 2) + ((-(4 * (pellSol hp).y) : ℤ) : ℝ) =
      omp (((p : ℝ) + 1) / 4) (√p / 2) * (((-(p * (p + 1) ^ 2 * (pellSol hp).y) : ℤ) : ℝ) *
        omp (((p : ℝ) + 1) / 4) (√p / 2) + (pellSol hp).x) := by
  rw [cycle_ratio hp]; ring

/-- **Both ends of the axis.** The cycle fixes `−Ω₊` and `+Ω₊`, the two roots of `p(p + 1)² X² − 4`. -/
theorem cycle_axis_ends {p : ℕ} (hp : p.Prime) :
    ∀ x₀ : ℝ, x₀ = -omp (((p : ℝ) + 1) / 4) (√p / 2) ∨ x₀ = omp (((p : ℝ) + 1) / 4) (√p / 2) →
      (((pellSol hp).x : ℤ) : ℝ) * x₀ + ((-(4 * (pellSol hp).y) : ℤ) : ℝ) =
        x₀ * (((-(p * (p + 1) ^ 2 * (pellSol hp).y) : ℤ) : ℝ) * x₀ + (pellSol hp).x) ∧
      (p : ℝ) * (p + 1) ^ 2 * x₀ ^ 2 - 4 = 0 := by
  intro x₀ hx
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hsq := rung_omp_sq h1
  rcases hx with rfl | rfl
  · exact ⟨cycle_fixes hp, by rw [neg_sq]; linarith⟩
  · exact ⟨cycle_fixes_plus hp, by linarith⟩

/-- **The path of the hole of `3` comes back under `δ` after half the period.** -/
theorem half_period_three {Z₀ : ℝ} (hZ : |Z₀| < (((3 : ℕ) : ℝ) - 1) / 4) :
    Tendsto (fun t => dist (delta • rungPath 3 Z₀ t) (rungPath 3 Z₀ (t + period Nat.prime_three / 2))) atTop (𝓝 0) := by
  obtain ⟨hM, hk, hkM⟩ := rung_hyp Nat.prime_three
  have hs : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √(3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have ho : omp ((((3 : ℕ) : ℝ) + 1) / 4) (√((3 : ℕ) : ℝ) / 2) = √3 / 6 := by
    rw [rung_omp (by norm_num)]
    push_cast
    field_simp
    nlinarith
  have hx : ((7 : ℤ) : ℝ) * -omp ((((3 : ℕ) : ℝ) + 1) / 4) (√((3 : ℕ) : ℝ) / 2) + ((-2 : ℤ) : ℝ) =
      -omp ((((3 : ℕ) : ℝ) + 1) / 4) (√((3 : ℕ) : ℝ) / 2) *
        (((-24 : ℤ) : ℝ) * -omp ((((3 : ℕ) : ℝ) + 1) / 4) (√((3 : ℕ) : ℝ) / 2) + ((7 : ℤ) : ℝ)) := by
    rw [ho]; push_cast; nlinarith
  have h := hole_cycle hM hk hkM hZ (by norm_num : (7 : ℤ) * 7 - (-2) * (-24) = 1) hx
  have hl : 2 * Real.log |((-24 : ℤ) : ℝ) * -omp ((((3 : ℕ) : ℝ) + 1) / 4) (√((3 : ℕ) : ℝ) / 2) + ((7 : ℤ) : ℝ)| =
      period Nat.prime_three / 2 := by
    obtain ⟨h1, h2⟩ := pell_three
    have e : pellUnit Nat.prime_three = (7 + 4 * √3) ^ 2 := by
      rw [pellUnit, h1, h2]; push_cast; nlinarith
    rw [ho, period, e, Real.log_pow, Real.log_abs]
    have e2 : ((-24 : ℤ) : ℝ) * -(√3 / 6) + ((7 : ℤ) : ℝ) = 7 + 4 * √3 := by push_cast; ring
    rw [e2]; push_cast; ring
  rw [hl] at h
  exact h

end RH.TorusJoins

#print axioms RH.TorusJoins.cycle_fixes_plus
#print axioms RH.TorusJoins.cycle_axis_ends
#print axioms RH.TorusJoins.half_period_three
