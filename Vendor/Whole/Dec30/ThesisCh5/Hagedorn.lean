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

**What is proved here.**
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

/-- The hopping at which a mode condenses, in the pencil variable `t`. -/
def hop (q t : ℝ) : ℝ := t / (1 + q * t ^ 2)

/-- **The linear kernel is the Ihara pencil over `1 + qt²`.** -/
theorem pencil_split {q t : ℝ} (hq : 0 ≤ q) (a : ℝ) : (1 + q * t ^ 2) * (1 - a * hop q t) = 1 - a * t + q * t ^ 2 := by
  have h : 0 < 1 + q * t ^ 2 := by positivity
  unfold hop
  field_simp
  ring

/-- **The Hagedorn hopping is the exponent object inverted**: `hop q (q^{−s}) = 1/(q^s + q^{1−s})`. -/
theorem hop_exponent {q : ℝ} (hq : 0 < q) (s : ℝ) : hop q (q ^ (-s)) = 1 / (q ^ s + q ^ (1 - s)) := by
  have ha : 0 < q ^ s := rpow_pos_of_pos hq s
  unfold hop
  rw [rpow_neg hq.le, rpow_sub hq, rpow_one]
  field_simp

/-- **The functional equation**: `hop` is invariant under `t ↦ 1/(qt)`. -/
theorem hop_symm {q t : ℝ} (hq : 0 < q) (ht : t ≠ 0) : hop q (1 / (q * t)) = hop q t := by
  have h1 : 0 < 1 + q * t ^ 2 := by positivity
  unfold hop
  field_simp
  ring

/-- **Real hopping never passes the Ramanujan edge**: `|hop q t| ≤ 1/(2√q)`. -/
theorem hop_le {q : ℝ} (hq : 0 < q) (t : ℝ) : |hop q t| ≤ 1 / (2 * √q) := by
  have h1 : 0 < 1 + q * t ^ 2 := by positivity
  have hs : 0 < √q := sqrt_pos.2 hq
  unfold hop
  rw [abs_div, abs_of_pos h1, div_le_div_iff₀ h1 (by positivity)]
  have hsq : √q ^ 2 = q := sq_sqrt hq.le
  have ht : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [sq_nonneg (√q * |t| - 1), abs_nonneg t]

/-- The edge is reached at `t = 1/√q`, that is `s = ½`. -/
theorem hop_edge {q : ℝ} (hq : 0 < q) : hop q (1 / √q) = 1 / (2 * √q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hsq : √q ^ 2 = q := sq_sqrt hq.le
  unfold hop
  field_simp
  rw [hsq]
  ring

/-- The photon's Hagedorn hopping: `t = 1/q`, that is `s = 1`, gives `1/(q + 1)`. -/
theorem hop_photon {q : ℝ} (hq : 0 < q) : hop q (1 / q) = 1 / (q + 1) := by
  unfold hop
  field_simp

/-- **On the critical circle the hopping is real**: for `t = e^{iθ}/√q`, `t/(1 + qt²) = 1/(2√q cos θ)`, the Hagedorn point of the
mode `2√q cos θ`. -/
theorem critical_hop {q θ : ℝ} (hq : 0 < q) (hc : Real.cos θ ≠ 0) :
    let t : ℂ := Complex.exp (θ * Complex.I) / (√q : ℂ)
    t / (1 + (q : ℂ) * t ^ 2) = 1 / (2 * (√q : ℂ) * (Real.cos θ : ℂ)) := by
  intro t
  have hs : (√q : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 hq).ne'
  have hsq : (√q : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast sq_sqrt hq.le
  have he : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcos : ((Real.cos θ : ℝ) : ℂ) = (Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 2
    ring_nf
  have hinv : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hc' : ((Real.cos θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  have key : 1 + (q : ℂ) * t ^ 2 = Complex.exp (θ * Complex.I) * (2 * ((Real.cos θ : ℝ) : ℂ)) := by
    simp only [t]
    rw [div_pow, hsq, mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (q : ℂ) ≠ 0), hcos]
    linear_combination (-1 : ℂ) * hinv
  rw [key]
  simp only [t]
  field_simp

/-- **The photon condenses first.** At the photon's Hagedorn hopping `1/(q + 1)` every mode with `|a| ≤ 2√q` has Hessian
`1 − a/(q + 1)` at least `(√q − 1)²/(q + 1)`, which is positive. -/
theorem photon_first {q a : ℝ} (hq : 1 < q) (ha : |a| ≤ 2 * √q) :
    (√q - 1) ^ 2 / (q + 1) ≤ 1 - a / (q + 1) ∧ 0 < (√q - 1) ^ 2 / (q + 1) := by
  have hq1 : 0 < q + 1 := by linarith
  have hs1 : 1 < √q := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) hq
  have hsq : √q ^ 2 = q := sq_sqrt (by linarith)
  refine ⟨?_, div_pos (by nlinarith) hq1⟩
  rw [div_le_iff₀ hq1, sub_mul, div_mul_cancel₀ _ hq1.ne']
  nlinarith [le_abs_self a]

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

/-- `1 − λt + qt² > 0` on the band when `√q|t| < 1`. -/
theorem pencil_pos {q t θ : ℝ} (hq : 0 < q) (ht : |√q * t| < 1) : 0 < 1 - 2 * √q * Real.cos θ * t + q * t ^ 2 := by
  have hsq : √q ^ 2 = q := sq_sqrt hq.le
  have hc := Real.abs_cos_le_one θ
  have h1 : |2 * √q * Real.cos θ * t| ≤ 2 * |√q * t| := by
    rw [show 2 * √q * Real.cos θ * t = 2 * Real.cos θ * (√q * t) by ring, abs_mul, abs_mul, abs_two]
    nlinarith [abs_nonneg (√q * t)]
  have h2 : q * t ^ 2 = |√q * t| ^ 2 := by rw [sq_abs, mul_pow, hsq]
  nlinarith [le_abs_self (2 * √q * Real.cos θ * t), abs_nonneg (√q * t)]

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
