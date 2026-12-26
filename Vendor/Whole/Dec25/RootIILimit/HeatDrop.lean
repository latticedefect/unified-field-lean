import Vendor.Whole.Dec25.RootIILimit.KickSign
import Vendor.Whole.Dec25.RootIILimit.FlipLaw
import Vendor.Whole.Dec25.RootIILimit.SpeedGround

/-!
# The heat that the evolution alone can give: at most the drop of the lowest energy

`enN T n ε q` is the energy of `q` above the lowest one at the coupling `ε`; the heat is `|rate| · enN`. `F(ε) = lamN T (n + 1) 0 ε` is the lowest energy, `⟨V⟩` the mean of `V = ∑ d(z_i, z_{i+1})²` (`meanV`),
`lowV ε` that mean in the lowest state. For the Gowdy couplings `gRen Z ħ`, `cCl ħ` the rate is `ħZ (n + 1)/(2L)` at every time (`gRen_rate`: no time factor) and the coupling is `ε_τ = e^{−2τ}/(ħZ)²`.
`ħZ` plays the part of Planck's constant, so `ħZ · heat` is read as a classical energy. Below `s = e^{−2(τ−σ)}` for two times `σ ≤ τ`.

**1. One identity** (`enN_shift`). For a state of norm `1`: `enN ε₁ = enN ε₀ + (ε₁ − ε₀)⟨V⟩ − (F ε₁ − F ε₀)`. The exact statements here are this, `lowest_le` and the first law; the explicit sizes also rest on `lamN_le_sqrt`, `lamN_lower_bound` and `enN_kick_bound`.

**2. A sudden change** (`sudden_heat`, `sudden_heat_le`). The lowest state of the coupling `ε₀`, measured at `ε₁`, has `enN` equal to the gap between the curve `F` and its tangent at `ε₀`, exactly; it is at most
`(ε₁ − ε₀)(lowV ε₀ − lowV ε₁)`.

**3. The curve** (`concaveOn_lowest`, `lowV_antitone`, `eps_lowV_le`, `lowest_chord`). `F` is concave on `[0, ∞)`: **this is `lowest_le` restated**, not a new fact. Hence `lowV` does not increase and `ε · lowV ε ≤ F ε − F 0`.
* **`lowV_gowdy`, `lowV_gowdy_zero`**: with `lamN_le_sqrt`, in the lowest state at the coupling of the time `0` the mean of `∑ d(z_i, z_{i+1})²` is at most `K (n + 1) · ħZ · √(1 + (ħZ)²)`, one `K` for every number of points,
  every `Z`, `ħ`. So the mean square distance of neighbours is at most of the size `ħZ` where `ħZ` is bounded. It is an average over the links, from above only.

**4. The ceiling** (`heat_le_add`, `heat_ceiling`, `heat_ceiling_size`, `heat_ceiling_zero`). For any state of norm `1`, `enN(τ) ≤ enN(σ) + F(ε_σ) − F(ε_τ)`: the energy does not increase (`gowdy_energy_antitone`), so what is above the
lowest level can grow only by what the level drops. For the evolved lowest state the first term is `0`. In size, from the time `0`: heat at most `(1 − e^{−2τ}) K √(1 + (ħZ)²) (n + 1)²/(2L)`.
Backward in time: `heat_le_back`, `heat_ceiling_back`; for `|r| ≤ R`: `heat_ceiling_box`.

**5. The floor** (`energy_two_sided`, `heat_floor`, `heat_floor_defect`, `heat_floor_defect_ge`). `s E(σ) ≤ E(τ) ≤ E(σ)` for the whole energy without the rate, because its rate of fall is twice its coupling part, which is at most the
whole. Hence `s · enN(σ) − (F ε_τ − s F ε_σ) ≤ enN(τ)`; the subtracted term belongs to the lowest state alone and lies between `(1 − s) 4π² (n + 1)` and `(1 − s) F ε_τ`.

**6. The rate** (`meanV_sub_le`, `sub_meanV_le`, `hasDerivAt_enN`, `heat_rate_bounds`, `heat_deriv_start`). The derivative of `enN` is bounded on both sides by `(2/θ) enN` plus a term of the lowest states alone, for each `θ` in `(0, 1)`. The heat of the
evolved lowest state has derivative `0` at the starting time; `flips_at_once` (`FlipLaw.lean`) says that for two or more points it is positive at times as near after it as one likes.

**7. A kick, later** (`kick_heat_later`, `kick_floor_void`). The lowest state of the time `σ`, kicked by `t • h` then and carried on: with `J = ħZ t² C² L b²` and `S = K √(e^{−2σ} + (ħZ)²) (n + 1)²/(2L)`,
`s · heat(σ) − (1 − s) S ≤ heat(τ) ≤ J + (1 − s) S`. At `σ = 0` this is the made state `[(0, v, t • h)]` (`act_single_zero`, `KickSign.lean`).

**What this does not say.**
* **The ceiling has the same size `(n + 1)²` as `heat_square`** (`WindowStill.lean`) and does not move the floor (`core_heat_floor`, `split_lower_end`). It cannot be put into `core_heat_floor` alone: that takes a bound for every word, and the ceiling covers only the state without insertions; a bound of this size for all words would give back only that `ħZ (n + 1)²` does not vanish.
  What it adds is an explicit factor that vanishes with the time, and no bound assumed on `ħZ`. It covers the state without insertions, `heat_square` covers all words.
* **The size `(n + 1)²` is not the truth where the heat can be computed.** On the linear lattice the drop of the lowest energy is of the size `n²` and the heat is of the size `log n` (`heat_ge_log`, `heat_le_log`): the drop is
  almost all work, not heat. A computation, not a theorem (linear lattice, `ħ = L = 1`, no constant mode, from the time `0` to `1`; heat, ceiling, heat of the sudden change): 16 points: `0.223`, `102.7`, `32.5`;
  64 points: `0.274`, `1648`, `521`; 256 points: `0.359`, `26373`, `8335`.
* **The second derivative of the heat at the start is on paper only.** It would be `−4 ρ ε² F''(ε)`, `ρ` the rate, the same leading term as for the sudden change. The tree has no second derivative of the lowest energy, so
  only the first derivative is stated.
* **Inside the window, `ħZ (n + 1)² → ∞`, these lemmas do NOT show that a kick's energy survives to a later time.** A kick `t = 1/(ħZ)` has `ħZ · heat` at most `C² L b²`, while `ħZ · S` is `K ħZ √(1 + (ħZ)²) (n + 1)²/(2L)` (`σ = 0`), which tends to infinity
  there: the left side of `kick_heat_later` is then negative at any fixed later time. The reason is that the energy is only known to keep the part `s`, and the lost part is counted on the lowest state too, whose own
  energy is that large. This is not only a loose constant: `kick_floor_void` proves that `heat_floor` itself, with the exact subtracted term, has a left side at most `0` for such a kick once
  `s C² L² b² ≤ (1 − s) 2π² (ħZ (n + 1))²`, so at every fixed later time where `ħZ (n + 1) → ∞`. (Where `ħZ (n + 1)` stays bounded inside the window only the estimate by `S` is known to be void.) This is a limit of the method: it is
  not a proof that the energy of the kick is lost. A bound of the curvature of `F`, or a comparison of the kicked with the unkicked state in which the lowest energy cancels, would be one way; that either is needed is not proved.
* No lower bound of the energy of a kick is proved. Nothing here is about limit fields, no input of Root II is discharged, and nothing proves or refutes `RootIISplit`.

**How thin.** `enN_shift` is `form_shift` with the definition; `sudden_heat`, `heat_le_add`, `heat_ceiling`, `heat_deriv_start` are short corollaries; `concaveOn_lowest` is a rewriting. Sections 1 to 6 hold for any `H₀ + ε(τ) V` with `V ≥ 0`, `H₀ ≥ 0`
(the left half of `energy_two_sided`, `lowest_star`, `heat_floor_defect` and `heat_le_back` use the nonnegative kinetic part; they fail for a shifted `H₀`) and a falling coupling (with the rate of fall `2` where `s` appears); the lattice's own are `lamN_le_sqrt`, the coupling `e^{−2τ}/(ħZ)²`, the rate, the bound `4π²` per point and the size of the kick. For `n = 0` (one point) `V` is `0`, and the
statements hold. None is vacuous: `gowdy_path` gives the path `q` for every state of the form domain, and `exists_gowdyFlow` the evolution.

Used by name: `form_shift`, `meanV`, `lowV`, `lowV_eq`, `lowest_le` (`FlipHeat.lean`); `gowdy_first_law`, `gowdy_energy_antitone`, `gowdy_path`, `gowdy_eps_pos` (`FlipLaw.lean`); `enN`, `enN_eq`, `enN_nonneg`, `enN_vac`
(`TimesEnergy.lean`); `lamN_le_sqrt` (`SpeedGround.lean`); `enN_kick_bound` (with the constant of `enN_kick_le`: one sign costs `γ`, not `2γ`), `kick_heat_at`, `test_smul_bound` (`KickSign.lean`); `energyN`, `lamN_bounds`, `lamN_lower_bound` (`ManyPoints/Coupled.lean`);
`embN_injective` (`ManyPoints/Geometry.lean`); `norm_vac` (`ManyPoints/Lattice.lean`); `eps_nonneg`, `IsLatticeFlow` (`Root/Wave.lean`); `gRen_eps` (`Root/Lattice.lean`); `gRen_rate` (`Root/LatticeFlow.lean`).
New: the statements above. The identity of section 1 was inside the proofs of `lowV_continuous` (`FlipHeat.lean`) and `ground_near` (`SeedEvolve.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-! ## 1. One identity -/

/-- **The energy above the lowest one at two couplings**, for a state of norm `1`: it changes by the change of the coupling times the mean of `∑ d²`, less the change of the lowest energy. -/
theorem enN_shift (ε₀ ε₁ : ℝ) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    enN T n ε₁ q = enN T n ε₀ q + (ε₁ - ε₀) * meanV (embN (n + 1) q) - (lamN T (n + 1) 0 ε₁ - lamN T (n + 1) 0 ε₀) := by
  rw [enN_eq, enN_eq, form_shift ε₁ ε₀ q, hq]; ring

/-- `enN_vac` for the given vector over the lowest state. -/
theorem enN_of_vac {ε : ℝ} (hε : 0 ≤ ε) {q : QN (n + 1)} (hq : embN (n + 1) q = vac T (n + 1) hε) : enN T n ε q = 0 := by
  obtain ⟨q₀, h1, h2⟩ := enN_vac T n hε
  obtain rfl : q₀ = q := embN_injective (h1.trans hq.symm)
  exact h2

/-! ## 2. The heat of a sudden change of the coupling -/

/-- **The lowest state of the coupling `ε₀`, measured at the coupling `ε₁`, lies above the lowest energy by exactly the gap between the curve of the lowest energy and its tangent at `ε₀`.** -/
theorem sudden_heat {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (ε₁ : ℝ) {q : QN (n + 1)} (hq : embN (n + 1) q = vac T (n + 1) hε₀) :
    enN T n ε₁ q = lamN T (n + 1) 0 ε₀ + (ε₁ - ε₀) * lowV T n ε₀ - lamN T (n + 1) 0 ε₁ := by
  rw [enN_shift T n ε₀ ε₁ (by rw [hq, norm_vac]), enN_of_vac T n hε₀ hq, hq, ← lowV_eq T n hε₀]; ring

/-- It is at most the change of the coupling times the change of the mean of `∑ d²` in the lowest state. -/
theorem sudden_heat_le {ε₀ ε₁ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁) {q : QN (n + 1)} (hq : embN (n + 1) q = vac T (n + 1) hε₀) :
    enN T n ε₁ q ≤ (ε₁ - ε₀) * (lowV T n ε₀ - lowV T n ε₁) := by
  rw [sudden_heat T n hε₀ ε₁ hq]
  linarith [lowest_le T n hε₀ hε₁]

/-! ## 3. The lowest energy is concave in the coupling -/

/-- **The lowest energy is concave in the coupling.** This is `lowest_le` restated. -/
theorem concaveOn_lowest : ConcaveOn ℝ (Ici 0) (lamN T (n + 1) 0) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hm : 0 ≤ a • x + b • y := (convex_Ici (0 : ℝ)) hx hy ha hb hab
  have h1 := mul_le_mul_of_nonneg_left (lowest_le T n hx hm) ha
  have h2 := mul_le_mul_of_nonneg_left (lowest_le T n hy hm) hb
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul] at *
  linear_combination h1 + h2

/-- The mean of `∑ d²` in the lowest state does not increase with the coupling. -/
theorem lowV_antitone : AntitoneOn (lowV T n) (Ici 0) := fun x hx y hy hxy => by
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  · have h1 := lowest_le T n hx hy
    have h2 := lowest_le T n hy hx
    have h3 : (y - x) * lowV T n y ≤ (y - x) * lowV T n x := by linarith
    exact le_of_mul_le_mul_left h3 (sub_pos.2 h)

theorem lowest_nonneg {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ lamN T (n + 1) 0 ε := le_trans (by positivity) (lamN_lower_bound T (n + 1) hε 0)

/-- **The coupling energy of the lowest state is at most what the coupling has added to the lowest energy.** -/
theorem eps_lowV_le {ε : ℝ} (hε : 0 ≤ ε) : ε * lowV T n ε ≤ lamN T (n + 1) 0 ε - lamN T (n + 1) 0 0 := by
  linarith [lowest_le T n le_rfl hε]

/-- The curve of the lowest energy lies above its chord from the coupling `0`. -/
theorem lowest_chord {ε s : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    s * lamN T (n + 1) 0 ε + (1 - s) * lamN T (n + 1) 0 0 ≤ lamN T (n + 1) 0 (s * ε) := by
  have h := (concaveOn_lowest T n).2 (x := ε) (y := 0) hε self_mem_Ici h0 (sub_nonneg.2 h1) (by ring)
  simpa only [smul_eq_mul, mul_zero, add_zero] using h

theorem lowest_star {ε s : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ s) (h1 : s ≤ 1) : s * lamN T (n + 1) 0 ε ≤ lamN T (n + 1) 0 (s * ε) := by
  linarith [lowest_chord T n hε h0 h1, mul_nonneg (sub_nonneg.2 h1) (lowest_nonneg T n le_rfl)]

/-! ## 4. The rate of change of the heat -/

/-- The mean of `∑ d²` exceeds that of the lowest state by at most the energy above the lowest one, over the distance to a smaller coupling, plus a term of the lowest state alone. -/
theorem meanV_sub_le {a ε : ℝ} (ha : 0 ≤ a) (h : a < ε) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    meanV (embN (n + 1) q) - lowV T n ε ≤ enN T n ε q / (ε - a) + (lowV T n a - lowV T n ε) := by
  have h0 : 0 < ε - a := sub_pos.2 h
  have h1 := enN_nonneg T n ha q
  rw [enN_shift T n ε a hq] at h1
  have h2 := lowest_le T n (ha.trans h.le) ha
  have h3 : meanV (embN (n + 1) q) - lowV T n a ≤ enN T n ε q / (ε - a) := by
    rw [le_div_iff₀ h0]; linarith
  linarith

/-- The same from below, with a larger coupling. -/
theorem sub_meanV_le {a ε : ℝ} (hε : 0 ≤ ε) (h : ε < a) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    lowV T n ε - meanV (embN (n + 1) q) ≤ enN T n ε q / (a - ε) + (lowV T n ε - lowV T n a) := by
  have h0 : 0 < a - ε := sub_pos.2 h
  have h1 := enN_nonneg T n (hε.trans h.le) q
  rw [enN_shift T n ε a hq] at h1
  have h2 := lowest_le T n hε (hε.trans h.le)
  have h3 : lowV T n a - meanV (embN (n + 1) q) ≤ enN T n ε q / (a - ε) := by
    rw [le_div_iff₀ h0]; linarith
  linarith

/-- The energy is at least its coupling part. -/
theorem coup_le_energyN (ε : ℝ) (q : QN (n + 1)) : ε * meanV (embN (n + 1) q) ≤ energyN (n + 1) ε q := by
  rw [energyN, meanV]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)

/-! ## 5. The evolution with the couplings of the Gowdy metric -/

section gowdy

variable {L : ℝ} {n} {Z : ℝ → ℕ → ℝ} {ħ : ℝ}

/-- The coupling of a later time is the coupling of the earlier one times `e^{−2(τ−σ)}`. -/
theorem gowdy_eps_shift (hn : 0 < ħ * Z ħ n) (σ τ : ℝ) : eps (gRen Z ħ) n τ = Real.exp (-2 * (τ - σ)) * eps (gRen Z ħ) n σ := by
  rw [gRen_eps n hn.le, gRen_eps n hn.le, ← mul_div_assoc, ← Real.exp_add]
  congr 2; ring

variable (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)
include hn hL hV

/-- **The energy between two times**, without the rate: for `σ ≤ τ` and any state of norm `1`, `e^{−2(τ−σ)} E(σ) ≤ E(τ) ≤ E(σ)`. The right half is `gowdy_energy_antitone`. -/
theorem energy_two_sided {s : ℝ} {x : HN (n + 1)} (hx : ‖x‖ = 1) {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ s x) {σ τ : ℝ} (h : σ ≤ τ) :
    Real.exp (-2 * (τ - σ)) * energyN (n + 1) (eps (gRen Z ħ) n σ) (q σ) ≤ energyN (n + 1) (eps (gRen Z ħ) n τ) (q τ) ∧
      energyN (n + 1) (eps (gRen Z ħ) n τ) (q τ) ≤ energyN (n + 1) (eps (gRen Z ħ) n σ) (q σ) := by
  have hρ : 0 < ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) := by positivity
  have k2 := gowdy_energy_antitone T hn hL hV hx hq h
  have hd := fun t => (gowdy_first_law T hn hL hV hx hq t).1
  beta_reduce at k2 hd
  simp only [← gRen_eps n hn.le] at k2 hd
  refine ⟨?_, le_of_mul_le_mul_left k2 hρ⟩
  set ρ := ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)
  have hm : Monotone fun t => Real.exp (2 * t) * (ρ * energyN (n + 1) (eps (gRen Z ħ) n t) (q t)) := by
    have hD : ∀ t, HasDerivAt (fun t => Real.exp (2 * t) * (ρ * energyN (n + 1) (eps (gRen Z ħ) n t) (q t)))
        (2 * Real.exp (2 * t) * ρ * (energyN (n + 1) (eps (gRen Z ħ) n t) (q t) - eps (gRen Z ħ) n t * meanV (V t s x))) t := fun t =>
      ((((hasDerivAt_id t).const_mul 2).exp).mul (hd t)).congr_deriv (by simp only [id]; ring)
    refine monotone_of_deriv_nonneg (fun t => (hD t).differentiableAt) fun t => ?_
    rw [(hD t).deriv]
    have := coup_le_energyN n (eps (gRen Z ħ) n t) (q t)
    rw [hq t] at this
    exact mul_nonneg (by positivity) (sub_nonneg.2 this)
  have k3 := hm h
  beta_reduce at k3
  have e : Real.exp (2 * σ) = Real.exp (2 * τ) * Real.exp (-2 * (τ - σ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e] at k3
  refine le_of_mul_le_mul_left (a := Real.exp (2 * τ) * ρ) ?_ (by positivity)
  linarith

/-- **The evolution adds at most the drop of the lowest energy**: for any state of norm `1` and `σ ≤ τ`. -/
theorem heat_le_add {s : ℝ} {x : HN (n + 1)} (hx : ‖x‖ = 1) {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ s x) {σ τ : ℝ} (h : σ ≤ τ) :
    enN T n (eps (gRen Z ħ) n τ) (q τ) ≤
      enN T n (eps (gRen Z ħ) n σ) (q σ) + (lamN T (n + 1) 0 (eps (gRen Z ħ) n σ) - lamN T (n + 1) 0 (eps (gRen Z ħ) n τ)) := by
  have nq : ∀ t, ‖embN (n + 1) (q t)‖ = 1 := fun t => by rw [hq, LinearIsometryEquiv.norm_map, hx]
  have k := (energy_two_sided T hn hL hV hx hq h).2
  rw [enN, enN, nq, nq]
  linarith

/-- **The ceiling**: the lowest state of the time `σ`, carried to a later time, lies above the lowest energy by at most the drop of the lowest energy. -/
theorem heat_ceiling {σ : ℝ} {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ σ (vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ))) {τ : ℝ} (h : σ ≤ τ) :
    enN T n (eps (gRen Z ħ) n τ) (q τ) ≤ lamN T (n + 1) 0 (eps (gRen Z ħ) n σ) - lamN T (n + 1) 0 (eps (gRen Z ħ) n τ) := by
  have k := heat_le_add T hn hL hV (norm_vac T (n + 1) _) hq h
  rwa [enN_of_vac T n (eps_nonneg (gRen Z ħ) n σ) (by rw [hq, hV.refl]; rfl), zero_add] at k

/-- **The floor**: for any state of norm `1` and `σ ≤ τ` the energy above the lowest one keeps the part `e^{−2(τ−σ)}`, less a term of the lowest energy alone. -/
theorem heat_floor {s : ℝ} {x : HN (n + 1)} (hx : ‖x‖ = 1) {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ s x) {σ τ : ℝ} (h : σ ≤ τ) :
    Real.exp (-2 * (τ - σ)) * enN T n (eps (gRen Z ħ) n σ) (q σ) -
        (lamN T (n + 1) 0 (eps (gRen Z ħ) n τ) - Real.exp (-2 * (τ - σ)) * lamN T (n + 1) 0 (eps (gRen Z ħ) n σ)) ≤
      enN T n (eps (gRen Z ħ) n τ) (q τ) := by
  have nq : ∀ t, ‖embN (n + 1) (q t)‖ = 1 := fun t => by rw [hq, LinearIsometryEquiv.norm_map, hx]
  have k := (energy_two_sided T hn hL hV hx hq h).1
  rw [enN, enN, nq, nq]
  linarith

omit hL hV in
/-- The term subtracted in `heat_floor` is between `0` and `(1 − e^{−2(τ−σ)})` times the lowest energy of the later time. -/
theorem heat_floor_defect {σ τ : ℝ} (h : σ ≤ τ) :
    0 ≤ lamN T (n + 1) 0 (eps (gRen Z ħ) n τ) - Real.exp (-2 * (τ - σ)) * lamN T (n + 1) 0 (eps (gRen Z ħ) n σ) ∧
      lamN T (n + 1) 0 (eps (gRen Z ħ) n τ) - Real.exp (-2 * (τ - σ)) * lamN T (n + 1) 0 (eps (gRen Z ħ) n σ) ≤
        (1 - Real.exp (-2 * (τ - σ))) * lamN T (n + 1) 0 (eps (gRen Z ħ) n τ) := by
  have h1 : Real.exp (-2 * (τ - σ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h0 := Real.exp_nonneg (-2 * (τ - σ))
  have e := gowdy_eps_shift (n := n) hn σ τ
  have p := eps_nonneg (gRen Z ħ) n σ
  have k1 := lowest_star T n p h0 h1
  rw [← e] at k1
  have k2 : eps (gRen Z ħ) n τ ≤ eps (gRen Z ħ) n σ := by rw [e]; exact mul_le_of_le_one_left p h1
  have k3 := mul_le_mul_of_nonneg_left (lamN_bounds T (n + 1) (eps_nonneg (gRen Z ħ) n τ) k2 0).1 h0
  exact ⟨sub_nonneg.2 k1, by linarith⟩

/-- **Backward in time**, any state of norm `1`, `τ ≤ σ`. -/
theorem heat_le_back {s : ℝ} {x : HN (n + 1)} (hx : ‖x‖ = 1) {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ s x) {σ τ : ℝ} (h : τ ≤ σ) :
    enN T n (eps (gRen Z ħ) n τ) (q τ) ≤
      Real.exp (2 * (σ - τ)) * enN T n (eps (gRen Z ħ) n σ) (q σ) + (Real.exp (2 * (σ - τ)) - 1) * lamN T (n + 1) 0 (eps (gRen Z ħ) n σ) := by
  have k := mul_le_mul_of_nonneg_left (heat_floor T hn hL hV hx hq h) (Real.exp_nonneg (2 * (σ - τ)))
  have e : Real.exp (2 * (σ - τ)) * Real.exp (-2 * (σ - τ)) = 1 := by rw [← Real.exp_add]; simp
  have k2 : eps (gRen Z ħ) n σ ≤ eps (gRen Z ħ) n τ := by
    rw [gowdy_eps_shift (n := n) hn τ σ]
    exact mul_le_of_le_one_left (eps_nonneg _ n τ) (Real.exp_le_one_iff.2 (by linarith))
  have k3 := (lamN_bounds T (n + 1) (eps_nonneg (gRen Z ħ) n σ) k2 0).1
  linear_combination k + k3 - (enN T n (eps (gRen Z ħ) n τ) (q τ) + lamN T (n + 1) 0 (eps (gRen Z ħ) n τ)) * e

/-- **The ceiling backward in time**: the lowest state of the time `σ`, carried to an earlier time. -/
theorem heat_ceiling_back {σ : ℝ} {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ σ (vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ))) {τ : ℝ} (h : τ ≤ σ) :
    enN T n (eps (gRen Z ħ) n τ) (q τ) ≤ (Real.exp (2 * (σ - τ)) - 1) * lamN T (n + 1) 0 (eps (gRen Z ħ) n σ) := by
  have k := heat_le_back T hn hL hV (norm_vac T (n + 1) _) hq h
  rwa [enN_of_vac T n (eps_nonneg (gRen Z ħ) n σ) (by rw [hq, hV.refl]; rfl), mul_zero, zero_add] at k

/-- The derivative of the energy above the lowest one, without the rate. -/
theorem hasDerivAt_enN {s : ℝ} {x : HN (n + 1)} (hx : ‖x‖ = 1) {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ s x) (τ : ℝ) :
    HasDerivAt (fun t => enN T n (eps (gRen Z ħ) n t) (q t)) (-2 * eps (gRen Z ħ) n τ * (meanV (V τ s x) - lowV T n (eps (gRen Z ħ) n τ))) τ := by
  have hρ : ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) ≠ 0 := by positivity
  have h := (gowdy_first_law T hn hL hV hx hq τ).2.2.1
  beta_reduce at h
  rw [← lowV_eq T n (eps_nonneg (gRen Z ħ) n τ)] at h
  simp only [← gRen_eps n hn.le] at h
  set ρ := ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)
  refine ((h.const_mul ρ⁻¹).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · field_simp
  · beta_reduce; rw [inv_mul_cancel_left₀ hρ]

/-- **The rate of change of the energy above the lowest one is bounded by itself plus a term of the lowest state alone**, for any state of norm `1`, every time and every `θ` in `(0, 1)`:
with `Q = enN` and `ε` the coupling of the time, `−(2/θ) Q − 2ε(⟨V⟩_{(1−θ)ε} − ⟨V⟩_ε) ≤ dQ/dτ ≤ (2/θ) Q + 2ε(⟨V⟩_ε − ⟨V⟩_{(1+θ)ε})`, `⟨V⟩` in the lowest states. -/
theorem heat_rate_bounds {s : ℝ} {x : HN (n + 1)} (hx : ‖x‖ = 1) {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ s x) (τ : ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    -(2 / θ) * enN T n (eps (gRen Z ħ) n τ) (q τ) -
          2 * eps (gRen Z ħ) n τ * (lowV T n ((1 - θ) * eps (gRen Z ħ) n τ) - lowV T n (eps (gRen Z ħ) n τ)) ≤
        deriv (fun t => enN T n (eps (gRen Z ħ) n t) (q t)) τ ∧
      deriv (fun t => enN T n (eps (gRen Z ħ) n t) (q t)) τ ≤
        2 / θ * enN T n (eps (gRen Z ħ) n τ) (q τ) +
          2 * eps (gRen Z ħ) n τ * (lowV T n (eps (gRen Z ħ) n τ) - lowV T n ((1 + θ) * eps (gRen Z ħ) n τ)) := by
  have nq : ‖embN (n + 1) (q τ)‖ = 1 := by rw [hq, LinearIsometryEquiv.norm_map, hx]
  rw [(hasDerivAt_enN T hn hL hV hx hq τ).deriv, ← hq τ]
  have p := gowdy_eps_pos (n := n) hn τ
  set ε := eps (gRen Z ħ) n τ
  have tp : 0 < θ * ε := mul_pos h0 p
  have k1 := meanV_sub_le T n (a := (1 - θ) * ε) (ε := ε) (mul_nonneg (by linarith) p.le) (by linarith) nq
  have k2 := sub_meanV_le T n (a := (1 + θ) * ε) (ε := ε) p.le (by linarith) nq
  rw [show ε - (1 - θ) * ε = θ * ε by ring] at k1
  rw [show (1 + θ) * ε - ε = θ * ε by ring] at k2
  have e : 2 * ε * (enN T n ε (q τ) / (θ * ε)) = 2 / θ * enN T n ε (q τ) := by field_simp
  have k3 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 2 * ε by positivity)
  have k4 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 2 * ε by positivity)
  rw [mul_add, e] at k3 k4
  constructor <;> linarith

/-- **The heat of the evolved lowest state starts with derivative `0`.** -/
theorem heat_deriv_start {σ : ℝ} {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ σ (vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ))) :
    HasDerivAt (fun t => |rate L (gRen Z ħ) (cCl ħ) n t| * enN T n (eps (gRen Z ħ) n t) (q t)) 0 σ := by
  simp only [gRen_rate n hn hL]
  refine ((hasDerivAt_enN T hn hL hV (norm_vac T (n + 1) _) hq σ).const_mul _).congr_deriv ?_
  rw [hV.refl, lowV_eq T n (eps_nonneg (gRen Z ħ) n σ)]
  show _ * (_ * (meanV (vac T (n + 1) _) - _)) = 0
  rw [sub_self, mul_zero, mul_zero]

omit hL hV in
/-- The term subtracted in `heat_floor` is at least `(1 − e^{−2(τ−σ)}) · 4π² (n + 1)`. -/
theorem heat_floor_defect_ge {σ τ : ℝ} (h : σ ≤ τ) :
    (1 - Real.exp (-2 * (τ - σ))) * (4 * π ^ 2 * ((n : ℝ) + 1)) ≤
      lamN T (n + 1) 0 (eps (gRen Z ħ) n τ) - Real.exp (-2 * (τ - σ)) * lamN T (n + 1) 0 (eps (gRen Z ħ) n σ) := by
  have h1 : Real.exp (-2 * (τ - σ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have k1 := lowest_chord T n (eps_nonneg (gRen Z ħ) n σ) (Real.exp_nonneg (-2 * (τ - σ))) h1
  rw [← gowdy_eps_shift (n := n) hn σ τ] at k1
  have k2 := lamN_lower_bound T (n + 1) (le_refl (0 : ℝ)) 0
  push_cast at k2
  linarith [mul_le_mul_of_nonneg_left k2 (sub_nonneg.2 h1)]

end gowdy

/-! ## 6. The sizes in the units of the Gowdy couplings -/

section size

/-- **The mean square distance of neighbours in the lowest state is at most of the size `ħZ e^τ` where that is bounded** (of the size `(ħZ e^τ)²` where it is large), uniformly in the number of points: at the time `τ`, with `w = ħZ e^τ`, the mean of
`∑ d(z_i, z_{i+1})²` in the lowest state is at most `K (n + 1) w √(1 + w²)`. -/
theorem lowV_gowdy : ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) {Z : ℝ → ℕ → ℝ} {ħ : ℝ}, 0 < ħ * Z ħ n → ∀ τ : ℝ,
    lowV T n (eps (gRen Z ħ) n τ) ≤ K * ((n : ℝ) + 1) * (ħ * Z ħ n * Real.exp τ * √(1 + (ħ * Z ħ n * Real.exp τ) ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := lamN_le_sqrt
  refine ⟨K, hK0, fun {κ} T n {Z ħ} hn τ => ?_⟩
  have e0 : eps (gRen Z ħ) n τ = 1 / (ħ * Z ħ n * Real.exp τ) ^ 2 := by
    rw [gRen_eps n hn.le, mul_pow _ (Real.exp τ), ← Real.exp_nat_mul, show -2 * τ = -(((2 : ℕ) : ℝ) * τ) by push_cast; ring, Real.exp_neg]
    field_simp
  have hw : 0 < ħ * Z ħ n * Real.exp τ := by positivity
  have hε := eps_nonneg (gRen Z ħ) n τ
  have k1 := eps_lowV_le T n hε
  have k2 := hK T (n + 1) hε
  have k3 := lowest_nonneg T n (le_refl (0 : ℝ))
  rw [e0] at k1 k2 ⊢
  set w := ħ * Z ħ n * Real.exp τ
  push_cast at k2
  have e1 : w * √(1 + 1 / w ^ 2) = √(1 + w ^ 2) := by
    rw [← Real.sqrt_sq hw.le, ← Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le]
    congr 1; field_simp; ring
  have k4 : 1 / w ^ 2 * lowV T n (1 / w ^ 2) ≤ K * ((n : ℝ) + 1) * √(1 + 1 / w ^ 2) := by linarith
  have k5 := mul_le_mul_of_nonneg_left k4 (sq_nonneg w)
  calc lowV T n (1 / w ^ 2) = w ^ 2 * (1 / w ^ 2 * lowV T n (1 / w ^ 2)) := by field_simp
    _ ≤ _ := k5
    _ = K * ((n : ℝ) + 1) * (w * (w * √(1 + 1 / w ^ 2))) := by ring
    _ = _ := by rw [e1]

/-- At the time `0`: at most `K (n + 1) · ħZ · √(1 + (ħZ)²)`. -/
theorem lowV_gowdy_zero : ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) {Z : ℝ → ℕ → ℝ} {ħ : ℝ}, 0 < ħ * Z ħ n →
    meanV (vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0)) ≤ K * ((n : ℝ) + 1) * (ħ * Z ħ n * √(1 + (ħ * Z ħ n) ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := lowV_gowdy
  refine ⟨K, hK0, fun {κ} T n {Z ħ} hn => ?_⟩
  have k := hK T n hn 0
  rwa [Real.exp_zero, mul_one, lowV_eq T n (eps_nonneg (gRen Z ħ) n 0)] at k

/-- The rate times the lowest energy is at most `K √(e^{−2σ} + (ħZ)²) (n + 1)²/(2L)`. -/
theorem lowest_size : ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ}, 0 < ħ * Z ħ n → 0 < L → ∀ σ : ℝ,
    ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * lamN T (n + 1) 0 (eps (gRen Z ħ) n σ) ≤
      K * √(Real.exp (-2 * σ) + (ħ * Z ħ n) ^ 2) * ((n : ℝ) + 1) ^ 2 / (2 * L) := by
  obtain ⟨K, hK0, hK⟩ := lamN_le_sqrt
  refine ⟨K, hK0, fun {κ} T n {L Z ħ} hn hL σ => ?_⟩
  have k2 := hK T (n + 1) (eps_nonneg (gRen Z ħ) n σ)
  rw [gRen_eps n hn.le] at k2 ⊢
  push_cast at k2
  set z := ħ * Z ħ n
  have e1 : z * √(1 + Real.exp (-2 * σ) / z ^ 2) = √(Real.exp (-2 * σ) + z ^ 2) := by
    rw [← Real.sqrt_sq hn.le, ← Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hn.le]
    congr 1; field_simp; ring
  rw [← e1]
  refine (mul_le_mul_of_nonneg_left k2 (by positivity)).trans (le_of_eq (by ring))

/-- **Any state of norm `1`, between two times, in the units of the heat**: with `S = K √(e^{−2σ} + (ħZ)²) (n + 1)²/(2L)` and `s = e^{−2(τ−σ)}`, for `σ ≤ τ`,
`s · heat(σ) − (1 − s) S ≤ heat(τ) ≤ heat(σ) + (1 − s) S`. -/
theorem heat_between : ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ}, 0 < ħ * Z ħ n → 0 < L →
    ∀ {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V → ∀ {s : ℝ} {x : HN (n + 1)}, ‖x‖ = 1 →
    ∀ {q : ℝ → QN (n + 1)}, (∀ τ, embN (n + 1) (q τ) = V τ s x) → ∀ {σ τ : ℝ}, σ ≤ τ →
    Real.exp (-2 * (τ - σ)) * (|rate L (gRen Z ħ) (cCl ħ) n σ| * enN T n (eps (gRen Z ħ) n σ) (q σ)) -
          (1 - Real.exp (-2 * (τ - σ))) * (K * √(Real.exp (-2 * σ) + (ħ * Z ħ n) ^ 2) * ((n : ℝ) + 1) ^ 2 / (2 * L)) ≤
        |rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) (q τ) ∧
      |rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) (q τ) ≤
        |rate L (gRen Z ħ) (cCl ħ) n σ| * enN T n (eps (gRen Z ħ) n σ) (q σ) +
          (1 - Real.exp (-2 * (τ - σ))) * (K * √(Real.exp (-2 * σ) + (ħ * Z ħ n) ^ 2) * ((n : ℝ) + 1) ^ 2 / (2 * L)) := by
  obtain ⟨K, hK0, hK⟩ := lowest_size
  refine ⟨K, hK0, fun {κ} T n {L Z ħ} hn hL {V} hV {s x} hx {q} hq {σ τ} h => ?_⟩
  have hρ : 0 ≤ ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) := by positivity
  have h1 : 0 ≤ 1 - Real.exp (-2 * (τ - σ)) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have k0 := mul_le_mul_of_nonneg_left (hK T n hn hL σ) h1
  have k1 := mul_le_mul_of_nonneg_left (heat_floor T hn hL hV hx hq h) hρ
  have k2 := mul_le_mul_of_nonneg_left (heat_le_add T hn hL hV hx hq h) hρ
  obtain ⟨d1, d2⟩ := heat_floor_defect T (n := n) hn h
  have e : eps (gRen Z ħ) n τ ≤ eps (gRen Z ħ) n σ := by
    rw [gowdy_eps_shift (n := n) hn σ τ]
    exact mul_le_of_le_one_left (eps_nonneg _ n σ) (sub_nonneg.1 h1)
  have k3 := (lamN_bounds T (n + 1) (eps_nonneg (gRen Z ħ) n τ) e 0).1
  have d3 := mul_le_mul_of_nonneg_left (d2.trans (mul_le_mul_of_nonneg_left k3 h1)) hρ
  have d4 := mul_le_mul_of_nonneg_left d1 hρ
  rw [gRen_rate n hn hL, gRen_rate n hn hL, abs_of_nonneg hρ]
  constructor <;> linarith

/-- **The ceiling with its size**: the lowest state of the time `σ` has, at a later time `τ`, heat at most `(1 − e^{−2(τ−σ)}) · K √(e^{−2σ} + (ħZ)²) (n + 1)²/(2L)`. -/
theorem heat_ceiling_size : ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ}, 0 < ħ * Z ħ n → 0 < L →
    ∀ {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V → ∀ {σ : ℝ} {q : ℝ → QN (n + 1)},
    (∀ τ, embN (n + 1) (q τ) = V τ σ (vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ))) → ∀ {τ : ℝ}, σ ≤ τ →
    |rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) (q τ) ≤
      (1 - Real.exp (-2 * (τ - σ))) * (K * √(Real.exp (-2 * σ) + (ħ * Z ħ n) ^ 2) * ((n : ℝ) + 1) ^ 2 / (2 * L)) := by
  obtain ⟨K, hK0, hK⟩ := heat_between
  refine ⟨K, hK0, fun {κ} T n {L Z ħ} hn hL {V} hV {σ q} hq {τ} h => ?_⟩
  have k := (hK T n hn hL hV (norm_vac T (n + 1) _) hq h).2
  rwa [enN_of_vac T n (eps_nonneg (gRen Z ħ) n σ) (by rw [hq, hV.refl]; rfl), mul_zero, zero_add] at k

/-- **From the time `0`**: heat at most `(1 − e^{−2τ}) K √(1 + (ħZ)²) (n + 1)²/(2L)`, and `ħZ · heat` at most `ħZ` times that. -/
theorem heat_ceiling_zero : ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ}, 0 < ħ * Z ħ n → 0 < L →
    ∀ {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V → ∀ {q : ℝ → QN (n + 1)},
    (∀ τ, embN (n + 1) (q τ) = V τ 0 (vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0))) → ∀ {τ : ℝ}, 0 ≤ τ →
    |rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) (q τ) ≤
        (1 - Real.exp (-2 * τ)) * (K * √(1 + (ħ * Z ħ n) ^ 2) * ((n : ℝ) + 1) ^ 2 / (2 * L)) ∧
      ħ * Z ħ n * (|rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) (q τ)) ≤
        (1 - Real.exp (-2 * τ)) * (K * (ħ * Z ħ n * √(1 + (ħ * Z ħ n) ^ 2)) * ((n : ℝ) + 1) ^ 2 / (2 * L)) := by
  obtain ⟨K, hK0, hK⟩ := heat_ceiling_size
  refine ⟨K, hK0, fun {κ} T n {L Z ħ} hn hL {V} hV {q} hq {τ} h => ?_⟩
  have k := hK T n hn hL hV hq h
  rw [sub_zero, mul_zero, Real.exp_zero] at k
  exact ⟨k, (mul_le_mul_of_nonneg_left k hn.le).trans (le_of_eq (by ring))⟩

/-- **On both sides of the time `0`**: for `|r| ≤ R` the heat of the evolved lowest state of the time `0` is at most `(e^{2R} − 1) K √(1 + (ħZ)²) (n + 1)²/(2L)`. -/
theorem heat_ceiling_box : ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ}, 0 < ħ * Z ħ n → 0 < L →
    ∀ {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V → ∀ {q : ℝ → QN (n + 1)},
    (∀ τ, embN (n + 1) (q τ) = V τ 0 (vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0))) → ∀ {R r : ℝ}, r ∈ Icc (-R) R →
    |rate L (gRen Z ħ) (cCl ħ) n r| * enN T n (eps (gRen Z ħ) n r) (q r) ≤
      (Real.exp (2 * R) - 1) * (K * √(1 + (ħ * Z ħ n) ^ 2) * ((n : ℝ) + 1) ^ 2 / (2 * L)) := by
  obtain ⟨K, hK0, hK⟩ := lowest_size
  refine ⟨K, hK0, fun {κ} T n {L Z ħ} hn hL {V} hV {q} hq {R r} hr => ?_⟩
  have hρ : 0 ≤ ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) := by positivity
  have k0 := hK T n hn hL 0
  rw [mul_zero, Real.exp_zero] at k0
  have hF := lowest_nonneg T n (eps_nonneg (gRen Z ħ) n 0)
  have key : enN T n (eps (gRen Z ħ) n r) (q r) ≤ (Real.exp (2 * R) - 1) * lamN T (n + 1) 0 (eps (gRen Z ħ) n 0) := by
    rcases le_total 0 r with h | h
    · have k1 := heat_ceiling T hn hL hV hq h
      have k2 := (heat_floor_defect T (n := n) hn h).1
      rw [sub_zero] at k2
      have k3 : 1 - Real.exp (-2 * r) ≤ Real.exp (2 * R) - 1 := by
        have a := Real.add_one_le_exp (-2 * r)
        have b := Real.add_one_le_exp (2 * R)
        linarith [hr.2]
      linarith [mul_le_mul_of_nonneg_right k3 hF]
    · refine (heat_ceiling_back T hn hL hV hq h).trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1) hF)
      linarith [hr.1]
  have hR : 0 ≤ Real.exp (2 * R) - 1 := by
    have := Real.add_one_le_exp (2 * R)
    linarith [hr.1, hr.2]
  rw [gRen_rate n hn hL, abs_of_nonneg hρ]
  linarith [mul_le_mul_of_nonneg_left key hρ, mul_le_mul_of_nonneg_left k0 hR]

end size

/-! ## 7. A kick, at a later time -/

section kick

/-- **The kick at a later time, from above and from below.** The lowest state of the time `σ` is kicked by `t • h` at that time and carried on. With `s = e^{−2(τ−σ)}`, `S = K √(e^{−2σ} + (ħZ)²) (n + 1)²/(2L)`
and `J = ħZ t² C² L b²`: at the time of the kick the heat is at most `J`, and for `τ ≥ σ`, `s · heat(σ) − (1 − s) S ≤ heat(τ) ≤ J + (1 − s) S`. -/
theorem kick_heat_later : ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ}, 0 < ħ * Z ħ n → 0 < L →
    ∀ {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V →
    ∀ {A : ℕ → ℕ → Obs} {C b : ℝ} {v : ℕ}, Slope C (A n v) → ∀ h : Test L, (∀ x, |h.1 x| ≤ b) → ∀ t σ : ℝ,
    ∃ q : ℝ → QN (n + 1), (∀ τ, embN (n + 1) (q τ) = V τ σ (phaseU (smear L A n v (t • h)) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ)))) ∧
      |rate L (gRen Z ħ) (cCl ħ) n σ| * enN T n (eps (gRen Z ħ) n σ) (q σ) ≤ ħ * Z ħ n * t ^ 2 * (C ^ 2 * L * b ^ 2) ∧
      ∀ τ, σ ≤ τ →
        Real.exp (-2 * (τ - σ)) * (|rate L (gRen Z ħ) (cCl ħ) n σ| * enN T n (eps (gRen Z ħ) n σ) (q σ)) -
              (1 - Real.exp (-2 * (τ - σ))) * (K * √(Real.exp (-2 * σ) + (ħ * Z ħ n) ^ 2) * ((n : ℝ) + 1) ^ 2 / (2 * L)) ≤
            |rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) (q τ) ∧
          |rate L (gRen Z ħ) (cCl ħ) n τ| * enN T n (eps (gRen Z ħ) n τ) (q τ) ≤
            ħ * Z ħ n * t ^ 2 * (C ^ 2 * L * b ^ 2) +
              (1 - Real.exp (-2 * (τ - σ))) * (K * √(Real.exp (-2 * σ) + (ħ * Z ħ n) ^ 2) * ((n : ℝ) + 1) ^ 2 / (2 * L)) := by
  obtain ⟨K, hK0, hK⟩ := heat_between
  refine ⟨K, hK0, fun {κ} T n {L Z ħ} hn hL {V} hV {A C b v} hB h hb t σ => ?_⟩
  obtain ⟨p, h1, h2⟩ := kick_heat_at T n hn hL hB h hb t σ
  obtain ⟨q, hq⟩ := gowdy_path T hn hL hV σ p
  have e : q σ = p := embN_injective (by rw [hq, hV.refl]; rfl)
  rw [h1] at hq
  rw [← e] at h2
  refine ⟨q, hq, h2, fun τ hτ => ?_⟩
  obtain ⟨k1, k2⟩ := hK T n hn hL hV (by rw [LinearIsometryEquiv.norm_map, norm_vac]) hq hτ
  exact ⟨k1, by linarith⟩

/-- **Where `heat_floor` says nothing about a kick.** For the lowest state of the time `σ` kicked by `t • h`, the left side of `heat_floor` is at most `0` as soon as
`e^{−2(τ−σ)} t² C² L² b² ≤ (1 − e^{−2(τ−σ)}) 2π² (n + 1)²`. For `t = 1/(ħZ)` that is `e^{−2(τ−σ)} C² L² b² ≤ (1 − e^{−2(τ−σ)}) 2π² (ħZ (n + 1))²`. -/
theorem kick_floor_void {κ : Type*} (T : WaveSystem κ) (n : ℕ) {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) {A : ℕ → ℕ → Obs} {C b : ℝ} {v : ℕ}
    (hB : Slope C (A n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) (t : ℝ) {σ τ : ℝ} (hτ : σ ≤ τ) {p : QN (n + 1)}
    (hp : embN (n + 1) p = phaseU (smear L A n v (t • h)) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ)))
    (hs : Real.exp (-2 * (τ - σ)) * (t ^ 2 * (C ^ 2 * L ^ 2 * b ^ 2)) ≤ (1 - Real.exp (-2 * (τ - σ))) * (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2)) :
    Real.exp (-2 * (τ - σ)) * enN T n (eps (gRen Z ħ) n σ) p -
      (lamN T (n + 1) 0 (eps (gRen Z ħ) n τ) - Real.exp (-2 * (τ - σ)) * lamN T (n + 1) 0 (eps (gRen Z ħ) n σ)) ≤ 0 := by
  obtain ⟨p', -, h1, -, -, h2⟩ := enN_kick_bound T n hB (t • h) (test_smul_bound hb t) (eps_nonneg (gRen Z ħ) n σ)
  obtain rfl : p' = p := embN_injective (h1.trans hp.symm)
  rw [mul_pow, sq_abs] at h2
  have k1 := heat_floor_defect_ge T (n := n) hn hτ
  have k2 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-2 * (τ - σ)))
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine le_of_mul_le_mul_left (a := (n : ℝ) + 1) ?_ hN
  linarith [mul_le_mul_of_nonneg_left k1 hN.le]

end kick

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.enN_shift
#print axioms RH.GravityLaw.RootIILimit.sudden_heat
#print axioms RH.GravityLaw.RootIILimit.sudden_heat_le
#print axioms RH.GravityLaw.RootIILimit.concaveOn_lowest
#print axioms RH.GravityLaw.RootIILimit.lowV_antitone
#print axioms RH.GravityLaw.RootIILimit.eps_lowV_le
#print axioms RH.GravityLaw.RootIILimit.lowest_chord
#print axioms RH.GravityLaw.RootIILimit.meanV_sub_le
#print axioms RH.GravityLaw.RootIILimit.sub_meanV_le
#print axioms RH.GravityLaw.RootIILimit.energy_two_sided
#print axioms RH.GravityLaw.RootIILimit.heat_le_add
#print axioms RH.GravityLaw.RootIILimit.heat_ceiling
#print axioms RH.GravityLaw.RootIILimit.heat_floor
#print axioms RH.GravityLaw.RootIILimit.heat_floor_defect
#print axioms RH.GravityLaw.RootIILimit.heat_floor_defect_ge
#print axioms RH.GravityLaw.RootIILimit.heat_le_back
#print axioms RH.GravityLaw.RootIILimit.heat_ceiling_back
#print axioms RH.GravityLaw.RootIILimit.hasDerivAt_enN
#print axioms RH.GravityLaw.RootIILimit.heat_rate_bounds
#print axioms RH.GravityLaw.RootIILimit.heat_deriv_start
#print axioms RH.GravityLaw.RootIILimit.lowV_gowdy
#print axioms RH.GravityLaw.RootIILimit.lowV_gowdy_zero
#print axioms RH.GravityLaw.RootIILimit.lowest_size
#print axioms RH.GravityLaw.RootIILimit.heat_between
#print axioms RH.GravityLaw.RootIILimit.heat_ceiling_size
#print axioms RH.GravityLaw.RootIILimit.heat_ceiling_zero
#print axioms RH.GravityLaw.RootIILimit.heat_ceiling_box
#print axioms RH.GravityLaw.RootIILimit.kick_heat_later
#print axioms RH.GravityLaw.RootIILimit.kick_floor_void
