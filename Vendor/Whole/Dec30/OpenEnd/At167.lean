import Vendor.Whole.Dec30.OpenEnd.Echo
import Vendor.Whole.Dec27.ClosedLine.Surgery
import Vendor.Nov01.Ramanujan167

/-!
# The 167 network opened at a loop: the vacuum stays bound and the golden pair never leaks

Tom, 2026-12-30: "get it into lean and see how it connects"; "serach the tree properly".

**What the tree had**, used here by name. The 2-isogeny graph `B₂(167)` (`RH.Thesis.Ramanujan167.brandt167`), every row summing to
`3`, with loops at the classes `0`, `12`, `14`. The flip `frob167 = (4 6)(7 8)` (`RH.MonsterFlip.frob167_apply`), whose odd vectors
are exactly the golden plane `a gold1 + b gold2` (`RH.MonsterFlip.flipOdd167_iff`), on which `B₂` is the golden block
(`brandt167_gold1'`, `brandt167_gold2'`, `golden_flipOdd167`). The Ricci flow's surgery (`RH.ClosedLine.Surgery`): the golden
pair passes the cut at `0, 11, 12` because it vanishes there (`golden_shed`, `golden_survives`). The closed network is Ramanujan:
every Ihara root of a photon-free eigenvalue has `|u|² = ½` (`brandt167_ihara_rh_vendored`).

**The joins**, on `Echo.lean`'s open network with `q = 2`, `t = √2`.
* `row_sum`, `loops`: every row of `B₂(167)` sums to `2 + 1`, and the classes `0, 12, 14` carry loops, `1, 2, 1`.
* **`photon`**: open one loop at a class `c` into an end. The constant wave, carried on by `(1/√2)ᵏ` along the end, solves the
  opened network at `E = 3` with nothing coming in, and `D(1/√2) = 0` (`RH.OpenEnd.photon_bound`, `photon_zero`): the vacuum stays
  bound, at `z = 1/√2`.
* `wave`, **`B_wave`**: `gold1 + x gold2` with `x² = x + 1` is an eigenvector of `B₂(167)` with the eigenvalue `−x`: `−φ` for
  `x = φ`, `1/φ` for `x = 1 − φ` (`golden_energies`).
* **`golden_dark`**: at every class the flip fixes (all but `4, 6, 7, 8`, so every loop class and every shed class,
  `fixed_loops`, `fixed_shed`) the golden wave vanishes; so it solves the opened network with nothing on the end, at every `z`, and
  `D` vanishes at its energy for every `w` (`RH.OpenEnd.dark_mode`, `dark_zero`). **The golden pair never leaks**, for the same
  reason it passes the surgery: it vanishes where the network is cut.
* `real_entries`, **`unit`**: the opened network is real, so on `|z| = 1` its echo has size one (`RH.OpenEnd.echo_unit`).
* **`opened_167`**: these together at the three loop classes, with the closed network's Ramanujan bound beside them.

**What it teaches.** Cutting a loop of the 167 network open lets every wave out but two kinds. The vacuum stays: it is the bound
state at `z = 1/√2`, the pole of the echo at `s = 1`. The golden pair stays: it lives on the four classes the flip swaps, and the
flip fixes every loop, so the opening never touches it. What leaks are the other eleven waves, and their resonances are where
the echo has poles.

**Triviality check.** `photon` is the row sum; `golden_dark` is that an eigenvector vanishing at the opened class never feels the
opening; `B_wave` is the golden block. What is new is the reading: the golden pair's survival of the surgery and its darkness
when the network is opened are one fact (`golden_shed`), and the vacuum's binding is the echo's pole.

**What is not here.** Where the leaking resonances lie. By computation (plain Python, not Lean) their `Re s` spreads over
ranges such as `0.05` to `0.5` and does not line up.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.At167

open Matrix RH.Thesis.Ramanujan167 RH.MonsterFlip RH.OpenEnd
open RH.Thesis.GoldenFive (gold1 gold2)

/-- `B₂(167)` over `ℂ`. -/
def B : Matrix (Fin 15) (Fin 15) ℂ := brandt167.map (Int.cast : ℤ → ℂ)

theorem cast_mulVec (v : Fin 15 → ℤ) : B *ᵥ (fun i => (v i : ℂ)) = fun i => ((brandt167 *ᵥ v) i : ℂ) := by
  funext i
  exact ((Int.castRingHom ℂ).map_mulVec brandt167 v i).symm

theorem row_sum_int : ∀ i, ∑ j, brandt167 i j = 3 := by decide +kernel

/-- Every row of `B₂(167)` sums to `q + 1 = 3`. -/
theorem row_sum (i : Fin 15) : ∑ j, B i j = 2 + 1 := by
  have e : ∑ j, B i j = ((∑ j, brandt167 i j : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    rfl
  rw [e, row_sum_int i]
  norm_num

/-- The loops: `1` at `0`, `2` at `12`, `1` at `14`. -/
theorem loops : brandt167 0 0 = 1 ∧ brandt167 12 12 = 2 ∧ brandt167 14 14 = 1 := by decide +kernel

theorem sqrt2_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem sqrt2_ne : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)

/-- **The vacuum stays bound**: opened at any class, the 167 network has the constant wave at `E = 3`, `z = 1/√2`, with nothing
coming in, and `D(1/√2) = 0`. -/
theorem photon (c : Fin 15) :
    Wave (B - P c) c ((√2 : ℝ) : ℂ) (2 + 1) ((√2 : ℝ) : ℂ)⁻¹ 0 1 (fun _ => 1) ∧
      D (B - P c) c ((√2 : ℝ) : ℂ) (2 + 1) ((√2 : ℝ) : ℂ)⁻¹ = 0 :=
  ⟨(photon_bound B c sqrt2_sq sqrt2_ne row_sum).1, photon_zero B c sqrt2_sq sqrt2_ne row_sum⟩

/-! ## The golden pair -/

theorem gold1_odd : FlipOdd frob167 gold1 := (flipOdd167_iff gold1).2 ⟨1, 0, by simp⟩

theorem gold2_odd : FlipOdd frob167 gold2 := (flipOdd167_iff gold2).2 ⟨0, 1, by simp⟩

/-- A flip-odd vector vanishes where the flip stands still. -/
theorem vanish_fixed {v : Fin 15 → ℤ} (h : FlipOdd frob167 v) {c : Fin 15} (hc : frob167 c = c) : v c = 0 := by
  have h1 := h c
  rw [hc] at h1
  linarith

/-- The flip fixes the three loop classes. -/
theorem fixed_loops : frob167 0 = 0 ∧ frob167 12 = 12 ∧ frob167 14 = 14 := by decide

/-- The flip fixes the three classes the surgery sheds. -/
theorem fixed_shed : ∀ c ∈ RH.ClosedLine.Surgery.shed, frob167 c = c := by decide

/-- The golden wave `gold1 + x gold2`. -/
def wave (x : ℂ) : Fin 15 → ℂ := fun i => (gold1 i : ℂ) + x * (gold2 i : ℂ)

/-- **The golden wave is an eigenvector** with the eigenvalue `−x`, when `x² = x + 1`. -/
theorem B_wave {x : ℂ} (hx : x ^ 2 = x + 1) : B *ᵥ wave x = (-x) • wave x := by
  have hw : wave x = (fun i => (gold1 i : ℂ)) + x • (fun i => (gold2 i : ℂ)) := by
    funext i
    simp [wave]
  rw [hw, mulVec_add, mulVec_smul, cast_mulVec, cast_mulVec, brandt167_gold1', brandt167_gold2']
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul, Int.cast_neg, Int.cast_sub]
  linear_combination (gold2 i : ℂ) * hx

theorem wave_ne (x : ℂ) : wave x ≠ 0 := by
  intro h
  have h4 := congrFun h 4
  have g1 : gold1 4 = 1 := by decide
  have g2 : gold2 4 = 0 := by decide
  simp [wave, g1, g2] at h4

theorem wave_fixed {c : Fin 15} (hc : frob167 c = c) (x : ℂ) : wave x c = 0 := by
  simp [wave, vanish_fixed gold1_odd hc, vanish_fixed gold2_odd hc]

/-- The two golden energies: `−φ` (for `x = φ`) and `1/φ = −ψ` (for `x = ψ = 1 − φ`). -/
theorem golden_energies :
    ((Real.goldenRatio : ℝ) : ℂ) ^ 2 = Real.goldenRatio + 1 ∧ ((Real.goldenConj : ℝ) : ℂ) ^ 2 = Real.goldenConj + 1 ∧
      -(Real.goldenConj : ℝ) = (Real.goldenRatio)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Complex.ofReal_pow, Real.goldenRatio_sq]
    push_cast
    rfl
  · rw [← Complex.ofReal_pow, Real.goldenConj_sq]
    push_cast
    rfl
  · rw [Real.inv_goldenRatio]

/-- **The golden pair never leaks.** At every class the flip fixes, the golden wave solves the opened network with nothing on
the end, at every `z`, and `D` vanishes at its energy `−x` for every `w`. -/
theorem golden_dark {x : ℂ} (hx : x ^ 2 = x + 1) {c : Fin 15} (hc : frob167 c = c) (κ z w : ℂ) :
    Wave (B - P c) c κ (-x) z 0 0 (wave x) ∧ D (B - P c) c κ (-x) w = 0 :=
  ⟨dark_mode B c κ z (-x) (wave x) (B_wave hx) (wave_fixed hc x),
    dark_zero B c κ w (-x) (wave x) (B_wave hx) (wave_fixed hc x) (wave_ne x)⟩

/-! ## Probability is kept -/

theorem real_entries (c i j : Fin 15) : (starRingEnd ℂ) ((B - P c) i j) = (B - P c) i j := by
  rw [Matrix.sub_apply, map_sub]
  congr 1
  · simp [B]
  · simp only [P, diagonal_apply, Pi.single_apply]
    split_ifs <;> simp

/-- **Everything that goes in comes back out** on `|z| = 1`. -/
theorem unit {c : Fin 15} {z S : ℂ} {ψ : Fin 15 → ℂ} (hz : ‖z‖ = 1)
    (hD : D (B - P c) c ((√2 : ℝ) : ℂ) (((√2 : ℝ) : ℂ) * (z + z⁻¹)) z ≠ 0)
    (h : Wave (B - P c) c ((√2 : ℝ) : ℂ) (((√2 : ℝ) : ℂ) * (z + z⁻¹)) z 1 S ψ) : ‖S‖ = 1 :=
  echo_unit (real_entries c) (Complex.conj_ofReal _) (energy_real (Complex.conj_ofReal _) hz) hz hD h

/-! ## Together -/

/-- **The 167 network opened at a loop.** At each of the loop classes `0, 12, 14`: there is a loop to open; the vacuum stays bound
(`D(1/√2) = 0` at `E = 3`); the golden pair never leaks (`D` vanishes at `−φ` and at `1/φ = −ψ` for every `w`); and, closed, the
network is Ramanujan: every Ihara root of a photon-free eigenvalue has `|u|² = ½`. -/
theorem opened_167 :
    (∀ c ∈ ({0, 12, 14} : Finset (Fin 15)),
      1 ≤ brandt167 c c ∧ D (B - P c) c ((√2 : ℝ) : ℂ) (2 + 1) ((√2 : ℝ) : ℂ)⁻¹ = 0 ∧
        (∀ κ w : ℂ, D (B - P c) c κ (-(Real.goldenRatio : ℂ)) w = 0) ∧
        (∀ κ w : ℂ, D (B - P c) c κ (-(Real.goldenConj : ℂ)) w = 0)) ∧
      ∀ (v : Fin 15 → ℝ) (lam : ℝ), brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v →
        (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0 → v ≠ 0 → ∀ u : ℂ, 2 * u ^ 2 - lam * u + 1 = 0 → Complex.normSq u = 1 / 2 := by
  refine ⟨fun c hc => ?_, brandt167_ihara_rh_vendored⟩
  have hfix : frob167 c = c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have hloop : 1 ≤ brandt167 c c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨h1, h2, -⟩ := golden_energies
  exact ⟨hloop, (photon c).2, fun κ w => (golden_dark h1 hfix κ 0 w).2, fun κ w => (golden_dark h2 hfix κ 0 w).2⟩

end RH.OpenEnd.At167
