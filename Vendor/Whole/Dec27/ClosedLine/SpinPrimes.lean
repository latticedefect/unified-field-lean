import Vendor.Whole.Dec27.ClosedLine.Tension
import Vendor.Whole.Dec22.YangMillsTheta.AreaTransform
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# One closed orbit with all its spins is a gas of primes; the pile-up, and what the twist does to it

Tom, 2026-12-27: "there is no wave down here is all plank orbits spins", "likely.a prime number", "OMG the primes pile up to glueballs.. becase the twist,zoom up", "what did the primes pileing up in hartnod", "and the twist are something", and "I mean read the lean we have for the math".

The tree had, and this file uses by name: `RH.YangMillsTheta.mellin_ymTorus` (the Yang–Mills torus over all its areas is `Γ(s) ζ(2s)`), `mellin_ymTorusTwisted` (one unit of flux is the factor `1 - 2^(1-2s)` at the prime 2), `tendsto_tsum_weight`, Migdal's sum on the lattice torus (`torusZ_div_hasSum`), and `RH.VortexJoins.heat_flux_eq` (the sector with flux is the torus at four times the area: **the twist is a zoom**). What was missing is the orbit.

* `letter_spin`: a link may carry any spin `k/2`, `N = k + 1` states; one step multiplies it by `ĉ_k`.
* **`orbit_is_torus`**: a closed orbit of `m + 1` links carried through `n + 1` steps, summed over the spins it can carry, is the partition function of the Yang–Mills torus it sweeps. Exactly, at every coupling.
* `orbit_spins_limit`: at weak coupling that is `ymTorus`, the sum of `e^{-(N² - 1) t}` over the number of states `N`.
* **`primon`**: over all areas it is a product over the primes: the gas of Julia and of Hartnoll and Yang, at `2s`. A state is a number `N`, a particle is a prime `p`: the spin `(p - 1)/2`. The first is `N = 2`, spin `½`, the lightest orbit of `RH.PrimeOrbits.first_orbit`.
* **`pile_up`**: at `s = ½` the primes pile up: a pole, of residue `√π/2`.
* `flip_spin`: the centre flip multiplies the orbit round the torus by `(-1)^(N-1)`; `orbit_is_twisted_torus`: with that sign the sum is the torus with flux.
* **`twist_stops`**: with the twist there is no pile-up: at `s = ½` the value is `√π log 2`.

**What it says of the twist.** It is a factor at one prime, 2, because the centre of `SU(2)` has two elements; for `SU(3)` it is at 3 (`RH.SU3Torus.mellin_su3TorusTwisted`). It is not the sign on every prime that turns `ζ(s)` into `ζ(2s)/ζ(s)`. Both take the pole away.

**What is not here.** Four dimensions with the spatial plaquettes. An orbit here does not meet another, and its sheet is flat.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClosedLine

open Real Filter Topology YMCentre.Toy2D StatementsV3 RH.PrimeOrbits RH.OneLinkSphere RH.YangMillsTheta

/-! ### Every spin -/

/-- **The character of any spin is a letter**, at `ĉ_k`. -/
theorem letter_spin (β : ℝ) (k : ℕ) : Letter (sunHaar 2) (wt β) (chiC k) (cHat β k) := by
  have key : ∀ a b : SUN 2, ∫ g, wt β g * chiC k (a * g * b) ∂sunHaar 2 = cHat β k * chiC k (a * b) := fun a b => by
    have e : ∀ g, chiC k (a * g * b) = chiC k (g * (b * a)) := fun g => by
      show chiK k (a * g * b) = chiK k (g * (b * a))
      rw [mul_assoc, chiK_mul_comm, mul_assoc]
    simp only [e]
    rw [step_eq_act, act_linkKer_chiC, ContinuousMap.smul_apply, smul_eq_mul, kappa_eq_cHat openSU2CharacterStatements]
    show (Zβ β)⁻¹ * (cHat β k * Zβ β * chiK k (b * a)) = cHat β k * chiK k (a * b)
    rw [chiK_mul_comm k b a]
    have := (Zβ_pos β).ne'
    field_simp
  refine ⟨key, fun a b => ?_⟩
  rw [← key a b, ← MeasureTheory.integral_inv_eq_self (fun g => wt β g * chiC k (a * g * b)) (sunHaar 2)]
  simp only [wt_inv]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- `t` steps on an orbit of spin `k/2`. -/
theorem orbit_spin_iterate (β : ℝ) (k : ℕ) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) (t : ℕ) :
    (steps (sunHaar 2) (wt β) Finset.univ.toList)^[t] (loop (chiC k) p) = cHat β k ^ (p.length * t) • loop (chiC k) p := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, steps_smul, steps_loop (integral_wt β) (letter_spin β k) hp, smul_smul, ← pow_add, Nat.mul_succ]

/-- **An orbit with all its spins is the torus it sweeps.** -/
theorem orbit_is_torus {β : ℝ} (hβ : 0 < β) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) {m : ℕ} (hm : p.length = m + 1) (n : ℕ) :
    ∃ e : ℕ → ℝ, (∀ k, (steps (sunHaar 2) (wt β) Finset.univ.toList)^[n + 1] (loop (chiC k) p) = e k • loop (chiC k) p) ∧
      HasSum e (torusZ m n β 0 / Zβ β ^ ((m + 1) * (n + 1))) := by
  refine ⟨fun k => cHat β k ^ ((m + 1) * (n + 1)), fun k => by rw [orbit_spin_iterate β k hp, hm], ?_⟩
  have h := torusZ_div_hasSum m n hβ 0
  simpa only [ZMod.val_zero, mul_zero, pow_zero, one_mul] using h

/-- **With the sign of the flip it is the torus with flux.** -/
theorem orbit_is_twisted_torus {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    HasSum (fun k : ℕ => (-1) ^ k * cHat β k ^ ((m + 1) * (n + 1))) (torusZ m n β 1 / Zβ β ^ ((m + 1) * (n + 1))) := by
  have h := torusZ_div_hasSum m n hβ 1
  simpa only [ZMod.val_one, mul_one] using h

/-- **At weak coupling** the spins of an orbit that sweeps the area `t` add up to `∑ e^{-(N² - 1)t}`. -/
theorem orbit_spins_limit {ι : Type*} {l : Filter ι} {b : ι → ℝ} {A : ι → ℕ} {t : ℝ} (ht : 0 < t) (hb : Tendsto b l atTop) (hA : Tendsto (fun i => (A i : ℝ) / (2 * b i)) l (𝓝 t)) :
    Tendsto (fun i => ∑' k, cHat (b i) k ^ A i) l (𝓝 (ymTorus t)) := by
  have h := tendsto_tsum_weight ht hb hA (fun _ => 1) (fun _ => by norm_num)
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually_gt_atTop 0] with i hi
  exact tsum_congr fun k => by rw [RH.HeckeCoupling.cHat_eq_weight hi]

/-! ### The flip -/

theorem halfReTr_neg (g : SUN 2) : YMCentre.Compactified.halfReTr (RH.OneBox.negOne * g) = -YMCentre.Compactified.halfReTr g := by
  simp [YMCentre.Compactified.halfReTr, RH.OneBox.negOne, Matrix.trace_fin_two]; ring

theorem chi_flip (k : ℕ) (g : SUN 2) : chiC k (RH.OneBox.negOne * g) = (-1) ^ k * chiC k g := by
  show chiK k (RH.OneBox.negOne * g) = (-1) ^ k * chiK k g
  rw [RH.MigdalJoin.chiK_eq_cu, RH.MigdalJoin.chiK_eq_cu, halfReTr_neg, RH.WilsonLoops.cu_neg]

/-- **The flip sees whether `N` is even**: the orbit round the torus with `N = k + 1` states on each link is multiplied by `(-1)^(N-1)`. -/
theorem flip_spin {L : ℕ} [NeZero L] (k : ℕ) (z : Lk L → SUN 2) :
    loop (chiC k) (linePath L L) (flip RH.OneBox.negOne z) = (-1) ^ k * loop (chiC k) (linePath L L) z := by
  obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  have := hol_line_flip RH.OneBox.negOne z n (by omega)
  rw [← hn] at this
  rw [loop_apply, loop_apply, this, chi_flip]

/-! ### The primes -/

/-- **Over all areas the orbit is a gas of primes**, `∏_p (1 - p^{-2s})⁻¹`. -/
theorem primon {s : ℂ} (hs : 1 / 2 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(2 * s)))⁻¹) (mellin (fun t => (heatTrace t : ℂ)) s / Complex.Gamma s) := by
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  rw [mellin_ymTorus hs, mul_div_cancel_left₀ _ hG]
  exact riemannZeta_eulerProduct_hasProd (by simp; linarith)

/-- The side on which the gas converges. -/
def side : Set ℂ := {s | 1 / 2 < s.re}

theorem tendsto_double : Tendsto (fun s : ℂ => 2 * s) (𝓝[side] (1 / 2)) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℂ => 2 * s) (𝓝 (1 / 2)) (𝓝 (2 * (1 / 2))) := tendsto_id.const_mul 2
    rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs h
    have hs' : 1 / 2 < s.re := hs
    have := congrArg Complex.re (show 2 * s = 1 from h)
    simp at this; linarith

theorem tendsto_gamma_half : Tendsto Complex.Gamma (𝓝[side] (1 / 2)) (𝓝 (√π : ℂ)) := by
  have hd : DifferentiableAt ℂ Complex.Gamma (1 / 2) := Complex.differentiableAt_Gamma _ fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h := hd.continuousAt.tendsto
  rw [Complex.Gamma_one_half_eq, show ((π : ℂ) ^ (1 / 2 : ℂ)) = ((√π : ℝ) : ℂ) by rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow pi_pos.le]; norm_num] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **The primes pile up at `s = ½`**: a pole of residue `√π/2`. -/
theorem pile_up : Tendsto (fun s : ℂ => (s - 1 / 2) * mellin (fun t => (heatTrace t : ℂ)) s) (𝓝[side] (1 / 2)) (𝓝 ((√π : ℂ) / 2)) := by
  have h := ((riemannZeta_residue_one.comp tendsto_double).mul tendsto_gamma_half).div_const 2
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mellin_ymTorus hs]
  simp only [Function.comp]
  ring

theorem tendsto_factor : Tendsto (fun w : ℂ => (1 - 2 ^ (1 - w)) / (w - 1)) (𝓝[≠] 1) (𝓝 (Complex.log 2)) := by
  have hd : HasDerivAt (fun w : ℂ => (2 : ℂ) ^ (1 - w)) ((2 : ℂ) ^ (1 - (1 : ℂ)) * Complex.log 2 * -1) 1 :=
    ((hasDerivAt_id (1 : ℂ)).const_sub 1).const_cpow (Or.inl two_ne_zero)
  have h := (hasDerivAt_iff_tendsto_slope.1 hd).neg
  rw [sub_self, Complex.cpow_zero, one_mul, mul_neg_one, neg_neg] at h
  refine h.congr fun w => ?_
  rw [slope_def_field]
  simp only [sub_self, Complex.cpow_zero]
  rw [← neg_div, neg_sub]

/-- **The twist stops the pile-up**: with flux the value at `s = ½` is `√π log 2`. -/
theorem twist_stops : Tendsto (fun s : ℂ => mellin (fun t => (heatTraceTwisted t : ℂ)) s) (𝓝[side] (1 / 2)) (𝓝 ((√π : ℂ) * Complex.log 2)) := by
  have h := (((tendsto_factor.mul riemannZeta_residue_one).comp tendsto_double).mul tendsto_gamma_half)
  rw [mul_one, mul_comm] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 / 2 < s.re := hs
  have hne : 2 * s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this; linarith
  rw [mellin_ymTorusTwisted hs]
  simp only [Function.comp]
  field_simp

end RH.ClosedLine

end
