import Vendor.Whole.Dec30.ThesisCh5.Hop
import Vendor.Whole.Dec30.OpenEnd.SerreExchange
import Vendor.Whole.Dec30.ThesisCh9.GapFloor

/-!
# Thesis chapter 5: the Brandt Hamiltonian at the Hagedorn point, the exponent object, and the free energy per twisted sector

Tom, 2026-12-30: "Start chapter 5", "more so the hamiltonian and energy physics we can build on", "we're trying to check if the
math makes sense and build off mathematical physics ledges".

Chapter 5 §5.5 sets `H = 3I − B₂(167)` and reads it, in its items of 2026-11-16, as the Hessian of the free thermal holonomy model
on the isogeny quiver: one holonomy per supersingular curve, one letter of weight `z` per 2-isogeny, effective action
`Σ_n (1/n)⟨u_n, (1 − z_n B) u_n⟩` (Sundborg; Aharony–Marsano–Minwalla–Papadodimas–Van Raamsdonk). The form first degenerates at
the Perron point `z = 1/3`, the Hagedorn point, where it is `(3 − B)/3`; item (x) reads the Ramanujan bound as "no twisted sector
condenses before the photon", with margin `1 − 2√2/3`; item (viii) and the Hartnoll–Yang comparison (their eq. (91)) put the
large-level free energy on Serre's law. The chapter's own arithmetic is correct (checked against the tree below); here those
readings are made exact and joined to the tree.

**Used by name.** `RH.OpenEnd.SerreExchange.shells_averaged` (Serre's law averages every Ihara factor:
`∫ −log(1 − 2√q cos θ·t + qt²) dμ_q = ((q − 1)/2) log(1 − t²)`), `RH.HeckeAngleLaw.plancherel_mass`, `plancherel_nonneg`,
`plancherel_cont`; `RH.ThesisCh9.gap_ge`, `gap_floor_isGLB`, `floor_is_window` (Deligne's floor as the exact infimum over the
supersingular tower, and over `q + 1` the AdS window).

**Where things are (2026-12-30).** The hopping algebra (`hop`, `pencil_split`, `hop_exponent`, `hop_symm`, `hop_le`, `hop_edge`,
`hop_photon`, `critical_hop`, `photon_first`, `pencil_pos`) is in `ThesisCh5/Hop.lean`, which needs only Mathlib. This file keeps
the two theorems that need the Serre chain: `photon_first_tower` (GapFloor) and `cusp_free_energy` (SerreExchange).

**What is proved here (with Hop.lean).**
* `hop q t = t/(1 + qt²)`: the hopping (the weight of one letter, the cost per flip) at which a mode condenses, written in the
  pencil variable `t`. **`pencil_split`**: `(1 + qt²)(1 − a·hop q t) = 1 − at + qt²`: the linear kernel `1 − uB` of the holonomy
  model and of the Wilson fermion (§5.5.1) is the Ihara pencil `1 − tB + qt²` of Theorem 1.6.K, divided by `1 + qt²`.
* **`hop_exponent`**: `hop q (q^{−s}) = 1/(q^s + q^{1−s})`. The Hagedorn hopping of a mode is the reciprocal of Tom's exponent
  object `ℓ^ρ + ℓ^{1−ρ}`; `hop_symm`: it is invariant under `t ↦ 1/(qt)`, which is `s ↦ 1 − s`, the functional equation.
* **`hop_le`**, `hop_edge`: real `t` never gives a hopping beyond `1/(2√q)`, reached at `t = 1/√q` (`s = ½`). **`critical_hop`**:
  on the critical circle `t = e^{iθ}/√q` the hopping is real, `1/(2√q cos θ)`: the Hagedorn point of the mode `2√q cos θ`.
* **`photon_first`**: at the photon's Hagedorn hopping `1/(q + 1)` (`s = 1`, `hop_photon`) every mode with `|a| ≤ 2√q` has Hessian
  `1 − a/(q + 1) ≥ (√q − 1)²/(q + 1) > 0`. **`photon_first_tower`**: on the supersingular networks of `T_ℓ` at every prime level the
  Hessians of the cusp modes are bounded below by `(√ℓ − 1)²/(ℓ + 1)` and that is their greatest lower bound over the tower.
* **`cusp_free_energy`**: in the large-level limit (Serre's law) the Gaussian free energy of one twisted sector at hopping
  `hop q t` is `∫ −log(1 − hop q t·2√q cos θ) dμ_q = log(1 + qt²) + ((q − 1)/2) log(1 − t²)`, for `√q|t| < 1`.
  **`hagedorn_free_energy`**: at the photon's Hagedorn point it is `log(1 + 1/q) + ((q − 1)/2) log(1 − 1/q²)`, at `q = 2`
  `log(3/2) + ½ log(3/4) = log(3√3/4)`.

**What it teaches.**
* *The Hagedorn point of a mode is the exponent object, inverted.* A mode with Hecke eigenvalue `a = ℓ^ρ + ℓ^{1−ρ}` condenses at the
  hopping `1/(ℓ^ρ + ℓ^{1−ρ})`. The photon is `ρ = 1`, at `1/(ℓ + 1)`; every twisted sector is on the critical line `ρ = ½ + iγ`
  (Deligne), at `1/(2√ℓ cos(γ log ℓ))`, beyond `1/(2√ℓ)`; real (thermal) hopping stops at `1/(2√ℓ)`, the image of `ρ = ½`. So the
  Riemann hypothesis for the network is the statement that thermal hopping meets the photon's condensation and never a twisted
  sector's: the photon is the only mode that condenses in the confined phase.
* *The margin is exact over the tower, and it is the black hole's window.* The chapter's "uniformly in the level" is sharp: the
  stability margin of the twisted sectors at the photon's Hagedorn point never falls below `(√ℓ − 1)²/(ℓ + 1)` and comes
  arbitrarily close to it along the levels (Serre). That number is `1 − T_min/T_HP` of the AdS horizon with Hecke degree `ℓ`
  (`floor_is_window`), `1 − 2√2/3` at `ℓ = 2`, AdS₅. The ratio of the two condensation hoppings, `(1/(ℓ+1))/(1/(2√ℓ)) = 2√ℓ/(ℓ+1)`,
  is the root frame's `netRatio ℓ`.
* *The free energy per twisted sector has a closed form in the large-level limit, finite at the photon's Hagedorn point.* This is
  Hartnoll–Yang's averaged gas (their eq. (91)) carried from the pencil to the linear kernel the thesis uses; a particular level
  departs from it by its walk counts, as the chapter computes.

**What it is not.** The holonomy model on the quiver is the chapter's transplant (one bosonic letter per isogeny, the special
curves untreated), and the order of its transition is the sign of a quartic coefficient that eigenvalue data do not fix (§5.5.5
(iii)). Nothing here is a thermal state of an extremal cell; the hopping is a weight, not a temperature.

**Triviality check.** `pencil_split`, `hop_exponent`, `hop_symm`, `hop_le` are algebra; `critical_hop` is Euler's formula;
`photon_first_tower` is `gap_ge` and `gap_floor_isGLB` divided by `ℓ + 1`; `cusp_free_energy` is `shells_averaged` plus the constant
`log(1 + qt²)` integrated against a probability law.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh5

open Real RH.HeckeAngleLaw RH.OpenEnd.SerreExchange

/-- **The margin over the supersingular tower is exact.** On the networks of `T_ℓ` at every prime level the Hessians
`1 − l/(ℓ + 1)` of the cusp modes at the photon's Hagedorn point are at least `(√ℓ − 1)²/(ℓ + 1)`, and that is their greatest
lower bound. -/
theorem photon_first_tower (ℓ : Nat.Primes) :
    IsGLB {h : ℝ | ∃ j, ∃ l ∈ (RH.PastExtremal.brandtStep (RH.PastExtremal.SupersingularSerre.net ℓ j)).vals, h = 1 - l / (((ℓ : ℕ) : ℝ) + 1)}
      ((√((ℓ : ℕ) : ℝ) - 1) ^ 2 / (((ℓ : ℕ) : ℝ) + 1)) := by
  set L : ℝ := ((ℓ : ℕ) : ℝ)
  have hL : 0 < L + 1 := by positivity
  have hG := RH.ThesisCh9.gap_floor_isGLB ℓ
  refine ⟨?_, fun b hb => ?_⟩
  · rintro h ⟨j, l, hl, rfl⟩
    have := RH.ThesisCh9.gap_ge ℓ j hl
    rw [div_le_iff₀ hL, sub_mul, div_mul_cancel₀ _ hL.ne']
    linarith
  · by_contra hlt
    push_neg at hlt
    obtain ⟨c, ⟨j, l, hl, rfl⟩, -, hc⟩ := hG.exists_between (show (√L - 1) ^ 2 < b * (L + 1) by
      rwa [div_lt_iff₀ hL] at hlt)
    have := hb ⟨j, l, hl, rfl⟩
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hL] at this
    nlinarith

/-- **The free energy per twisted sector in the large-level limit.** -/
theorem cusp_free_energy {q t : ℝ} (hq : 1 < q) (ht : |√q * t| < 1) :
    ∫ θ in (0 : ℝ)..π, -Real.log (1 - hop q t * (2 * √q * Real.cos θ)) * plancherel q θ =
      Real.log (1 + q * t ^ 2) + (q - 1) / 2 * Real.log (1 - t ^ 2) := by
  have hq0 : 0 < q := by linarith
  have h1 : 0 < 1 + q * t ^ 2 := by positivity
  have hpt : ∀ θ, -Real.log (1 - hop q t * (2 * √q * Real.cos θ)) * plancherel q θ =
      -Real.log (1 - 2 * √q * Real.cos θ * t + q * t ^ 2) * plancherel q θ + Real.log (1 + q * t ^ 2) * plancherel q θ := by
    intro θ
    have hp := pencil_pos (θ := θ) hq0 ht
    have e : 1 - hop q t * (2 * √q * Real.cos θ) = (1 - 2 * √q * Real.cos θ * t + q * t ^ 2) / (1 + q * t ^ 2) := by
      rw [eq_div_iff h1.ne', ← pencil_split hq0.le (2 * √q * Real.cos θ)]; ring
    rw [e, Real.log_div hp.ne' h1.ne']
    ring
  have hc1 : Continuous fun θ => -Real.log (1 - 2 * √q * Real.cos θ * t + q * t ^ 2) * plancherel q θ :=
    ((Continuous.log (by fun_prop) fun θ => (pencil_pos (θ := θ) hq0 ht).ne').neg).mul (plancherel_cont hq)
  have hc2 : Continuous fun θ => Real.log (1 + q * t ^ 2) * plancherel q θ := continuous_const.mul (plancherel_cont hq)
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), shells_averaged hq ht,
    intervalIntegral.integral_const_mul, plancherel_mass hq]
  ring

/-- **At the photon's Hagedorn point** (`t = 1/q`): `log(1 + 1/q) + ((q − 1)/2) log(1 − 1/q²)`. -/
theorem hagedorn_free_energy {q : ℝ} (hq : 1 < q) :
    hop q (1 / q) = 1 / (q + 1) ∧
      ∫ θ in (0 : ℝ)..π, -Real.log (1 - hop q (1 / q) * (2 * √q * Real.cos θ)) * plancherel q θ =
        Real.log (1 + 1 / q) + (q - 1) / 2 * Real.log (1 - 1 / q ^ 2) := by
  have hq0 : 0 < q := by linarith
  refine ⟨hop_photon hq0, ?_⟩
  have ht : |√q * (1 / q)| < 1 := by
    have hs1 : 1 < √q := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) hq
    have hsq : √q ^ 2 = q := sq_sqrt hq0.le
    rw [abs_of_pos (by positivity), show √q * (1 / q) = 1 / √q by field_simp; nlinarith, div_lt_one (by positivity)]
    exact hs1
  rw [cusp_free_energy hq ht]
  congr 1
  · congr 1; field_simp
  · congr 2; field_simp

end RH.ThesisCh5
