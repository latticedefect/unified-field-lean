import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.Def_RH_BerryKeating

/-!
# A closed line with a tension breathes in equal steps of mass squared, `8πσ`

Tom, 2026-12-27: "there is no wave down here is all plank orbits spins", "the twist, zoom up", and to the shared step in mass squared of the glueball channels, "chase it it's likely right".

A circle of radius `r` and tension `σ` weighs `2πσr`. `RH.PrimeOrbits.steps_loop` is the lattice's form of this: an orbit weighs its length.

**The classical orbit.** `lag`: the Lagrangian of the relativistic circle, `mom` its momentum (`hasDerivAt_lag`), `en` its energy. **`en_sq`**: `M² = p² + (2πσr)²`. **`action_eq`**: one breath, out from a point and back, has the action `M²/(4σ)`. **`bohr_step`**: with the action in whole steps of `2π`, `M²` goes up by `8πσ`, whatever the constant.

**The quantum one.** `Eig ω g lam f`: on `r > 0`, `-f'' + (g/r² + ω² r²) f = lam f`: `M²` as an operator, `ω = 2πσ`. The number `g` holds the channel: the spin and the dimension (`reduce`). `up`: `(lam - 2ω²r²) f + 2ω · bk f`, where `bk f = r f' + f/2` is the tree's Berry–Keating generator, the zoom (`up_eq_bk`).
* **`Eig.up`**, `Eig.down`: the zoom carries a state at `lam` to one at `lam ± 4ω`. `g` does not enter.
* `down_up`, `up_down`: going up and down again multiplies by a number that does.
* **`tower`**: over the ground state `r^a e^{-ωr²/2}` there is a state at `ω(2a + 1) + 4ωn` for every `n`, none of them zero.
* **`on_tower`**: conversely, in a class of states that `down` does not leave and in which no `M²` is negative, every `M²` is on such a tower. Nothing is in between.
* **`breathing`**: with `ω = 2πσ` the step is `8πσ` in every channel and every dimension.

**What it is not.** The step for a circle that stays a circle. That a glueball is such a line is not derived from the lattice; the start of each tower, `2πσ(2a + 1)` here, is not the measured one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClosedLine

open Real

/-- A derivative, with the function and the value written another way. -/
theorem der {f g : ℝ → ℝ} {a b r : ℝ} (h : HasDerivAt f a r) (hf : ∀ s, g s = f s) (hv : b = a) : HasDerivAt g b r := by
  rw [show g = f from funext hf, hv]; exact h

theorem der_sq (r : ℝ) : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r

/-! ### The classical orbit -/

/-- The Lagrangian of a circle of tension `σ`, radius `r`, speed `v`. -/
def lag (σ r v : ℝ) : ℝ := -(2 * π * σ * r * √(1 - v ^ 2))

/-- Its momentum. -/
def mom (σ r v : ℝ) : ℝ := 2 * π * σ * r * v / √(1 - v ^ 2)

/-- Its energy. -/
def en (σ r v : ℝ) : ℝ := mom σ r v * v - lag σ r v

theorem hasDerivAt_lag (σ r : ℝ) {v : ℝ} (hv : v ^ 2 < 1) : HasDerivAt (lag σ r) (mom σ r v) v := by
  have h0 : 0 < 1 - v ^ 2 := by linarith
  have h1 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * v)) v := (der_sq v).const_sub 1
  have h2 := ((h1.sqrt h0.ne').const_mul (2 * π * σ * r)).neg
  refine der h2 (fun _ => rfl) ?_
  unfold mom
  have := (Real.sqrt_pos.2 h0).ne'
  field_simp

/-- **`M² = p² + (2πσr)²`.** -/
theorem en_sq (σ r : ℝ) {v : ℝ} (hv : v ^ 2 < 1) : en σ r v ^ 2 = mom σ r v ^ 2 + (2 * π * σ * r) ^ 2 := by
  have h0 : 0 < 1 - v ^ 2 := by linarith
  have hs := (Real.sqrt_pos.2 h0).ne'
  have hq := Real.sq_sqrt h0.le
  have e : en σ r v = 2 * π * σ * r / √(1 - v ^ 2) := by
    unfold en mom lag
    field_simp
    rw [hq]; ring
  rw [e, mom, div_pow, div_pow, hq]
  field_simp
  ring

/-- The action of one breath at mass `M`: twice the integral of the momentum from the point to the widest circle. -/
def action (σ M : ℝ) : ℝ := 2 * ∫ r in (0 : ℝ)..M / (2 * π * σ), √(M ^ 2 - (2 * π * σ * r) ^ 2)

theorem half_disc : ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) = π / 4 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => √(1 - x ^ 2)) MeasureTheory.volume a b := fun a b => (by fun_prop : Continuous fun x : ℝ => √(1 - x ^ 2)).intervalIntegrable a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1)
  have h2 : ∫ x in (-1 : ℝ)..0, √(1 - x ^ 2) = ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (fun x : ℝ => √(1 - x ^ 2))
    simpa using this.symm
  rw [h2, integral_sqrt_one_sub_sq] at h1
  linarith

/-- **One breath has the action `M²/(4σ)`.** -/
theorem action_eq {σ M : ℝ} (hσ : 0 < σ) (hM : 0 < M) : action σ M = M ^ 2 / (4 * σ) := by
  have hw : 0 < 2 * π * σ := by positivity
  have e : ∀ r, √(M ^ 2 - (2 * π * σ * r) ^ 2) = M * √(1 - (2 * π * σ / M * r) ^ 2) := fun r => by
    rw [← Real.sqrt_sq hM.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM.le]
    congr 1; field_simp
  unfold action
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun x => √(1 - x ^ 2)) (by positivity : 2 * π * σ / M ≠ 0)]
  rw [mul_zero, show 2 * π * σ / M * (M / (2 * π * σ)) = 1 by field_simp, half_disc, smul_eq_mul]
  field_simp
  try ring

/-- **Whole breaths: `M²` goes up by `8πσ`,** whatever the constant `c`. -/
theorem bohr_step {σ M M' c : ℝ} {n : ℕ} (hσ : 0 < σ) (hM : 0 < M) (hM' : 0 < M') (h : action σ M = 2 * π * (n + c)) (h' : action σ M' = 2 * π * (n + 1 + c)) : M' ^ 2 - M ^ 2 = 8 * π * σ := by
  rw [action_eq hσ hM, div_eq_iff (by positivity)] at h
  rw [action_eq hσ hM', div_eq_iff (by positivity)] at h'
  rw [h, h']; ring

/-! ### The quantum orbit -/

/-- On `r > 0`, `-f'' + (g/r² + ω² r²) f = lam f`; `f1` is the derivative of `f`. -/
structure Eig (ω g lam : ℝ) (f f1 : ℝ → ℝ) : Prop where
  d1 : ∀ r, 0 < r → HasDerivAt f (f1 r) r
  d2 : ∀ r, 0 < r → HasDerivAt f1 ((g / r ^ 2 + ω ^ 2 * r ^ 2 - lam) * f r) r

/-- The state one breath up. -/
def up (ω lam : ℝ) (f f1 : ℝ → ℝ) (r : ℝ) : ℝ := (lam + ω - 2 * ω ^ 2 * r ^ 2) * f r + 2 * ω * r * f1 r

/-- Its derivative. -/
def up1 (ω g lam : ℝ) (f f1 : ℝ → ℝ) (r : ℝ) : ℝ := -(4 * ω ^ 2 * r) * f r + (lam + 3 * ω - 2 * ω ^ 2 * r ^ 2) * f1 r + 2 * ω * r * ((g / r ^ 2 + ω ^ 2 * r ^ 2 - lam) * f r)

/-- **The step is the zoom**: `up f = (lam - 2ω²r²) f + 2ω (r f' + f/2)`. -/
theorem up_eq_bk {ω g lam : ℝ} {f f1 : ℝ → ℝ} (h : Eig ω g lam f f1) {r : ℝ} (hr : 0 < r) : up ω lam f f1 r = (lam - 2 * ω ^ 2 * r ^ 2) * f r + 2 * ω * RH.BerryKeating.bk f r := by
  unfold up RH.BerryKeating.bk
  rw [(h.d1 r hr).deriv]; ring

/-- **One breath up adds `4ω`,** in every channel `g`. -/
theorem Eig.up {ω g lam : ℝ} {f f1 : ℝ → ℝ} (h : Eig ω g lam f f1) : Eig ω g (lam + 4 * ω) (up ω lam f f1) (up1 ω g lam f f1) := by
  have q : ∀ (c d r : ℝ), HasDerivAt (fun r : ℝ => c - d * r ^ 2) (-(2 * d * r)) r := fun c d r =>
    der (((der_sq r).const_mul d).const_sub c) (fun _ => rfl) (by ring)
  have l : ∀ (d r : ℝ), HasDerivAt (fun r : ℝ => d * r) d r := fun d r => by simpa using (hasDerivAt_id r).const_mul d
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have := ((q (lam + ω) (2 * ω ^ 2) r).mul (h.d1 r hr)).add ((l (2 * ω) r).mul (h.d2 r hr))
    refine der this (fun s => ?_) ?_
    · simp only [RH.ClosedLine.up, Pi.add_apply, Pi.mul_apply]
    · unfold up1; ring
  · have hne := hr.ne'
    have hV : HasDerivAt (fun r : ℝ => g / r ^ 2 + ω ^ 2 * r ^ 2 - lam) (-(2 * g / r ^ 3) + 2 * ω ^ 2 * r) r := by
      have h1 : HasDerivAt (fun r : ℝ => g / r ^ 2) (-(2 * g / r ^ 3)) r := by
        have := ((der_sq r).inv (pow_ne_zero 2 hne)).const_mul g
        refine der this (fun s => ?_) ?_
        · simp only [Pi.inv_apply]; rw [div_eq_mul_inv]
        · field_simp
      have h2 : HasDerivAt (fun r : ℝ => ω ^ 2 * r ^ 2) (2 * ω ^ 2 * r) r := by
        exact der ((der_sq r).const_mul (ω ^ 2)) (fun _ => rfl) (by ring)
      exact (h1.add h2).sub_const lam
    have := (((l (-(4 * ω ^ 2)) r).mul (h.d1 r hr)).add ((q (lam + 3 * ω) (2 * ω ^ 2) r).mul (h.d2 r hr))).add ((l (2 * ω) r).mul (hV.mul (h.d1 r hr)))
    refine der this (fun s => ?_) ?_
    · simp only [up1, Pi.add_apply, Pi.mul_apply]; ring
    · simp only [RH.ClosedLine.up, Pi.mul_apply]; field_simp; ring

theorem Eig.neg {ω g lam : ℝ} {f f1 : ℝ → ℝ} (h : Eig ω g lam f f1) : Eig (-ω) g lam f f1 := ⟨h.d1, fun r hr => by simpa using h.d2 r hr⟩

/-- **One breath down takes `4ω` away.** -/
theorem Eig.down {ω g lam : ℝ} {f f1 : ℝ → ℝ} (h : Eig ω g lam f f1) : Eig ω g (lam - 4 * ω) (RH.ClosedLine.up (-ω) lam f f1) (up1 (-ω) g lam f f1) := by
  have := h.neg.up.neg
  rwa [neg_neg, show lam + 4 * -ω = lam - 4 * ω by ring] at this

/-- Up and then down. -/
theorem down_up {ω g lam : ℝ} (f f1 : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : up (-ω) (lam + 4 * ω) (up ω lam f f1) (up1 ω g lam f f1) r = ((lam + 2 * ω) ^ 2 - ω ^ 2 * (1 + 4 * g)) * f r := by
  have := hr.ne'
  unfold up up1; field_simp; ring

/-- Down and then up. -/
theorem up_down {ω g lam : ℝ} (f f1 : ℝ → ℝ) {r : ℝ} (hr : 0 < r) : up ω (lam - 4 * ω) (up (-ω) lam f f1) (up1 (-ω) g lam f f1) r = ((lam - 2 * ω) ^ 2 - ω ^ 2 * (1 + 4 * g)) * f r := by
  have := hr.ne'
  unfold up up1; field_simp; ring

/-- A state is not zero everywhere on `r > 0`. -/
def Alive (f : ℝ → ℝ) : Prop := ∃ r, 0 < r ∧ f r ≠ 0

theorem alive_up {ω g lam : ℝ} {f f1 : ℝ → ℝ} (hc : (lam + 2 * ω) ^ 2 - ω ^ 2 * (1 + 4 * g) ≠ 0) (hf : Alive f) (hd : Eig ω g lam f f1) : Alive (up ω lam f f1) := by
  by_contra hno
  unfold Alive at hno
  push Not at hno
  obtain ⟨r, hr, hr0⟩ := hf
  have h1 : up1 ω g lam f f1 r = 0 := by
    have h2 : HasDerivAt (up ω lam f f1) 0 r := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem (lt_mem_nhds hr) fun s hs => hno s hs)
    exact (hd.up.d1 r hr).unique h2
  have h3 := down_up (ω := ω) (g := g) (lam := lam) f f1 hr
  rw [RH.ClosedLine.up, hno r hr, h1] at h3
  exact mul_ne_zero hc hr0 (by linarith)

/-- The ground state of a channel. -/
def gnd (ω a : ℝ) (r : ℝ) : ℝ := r ^ a * exp (-(ω / 2 * r ^ 2))

theorem eig_gnd (ω a : ℝ) : Eig ω (a * (a - 1)) (ω * (2 * a + 1)) (gnd ω a) fun r => (a / r - ω * r) * gnd ω a r := by
  have h1 : ∀ r, 0 < r → HasDerivAt (gnd ω a) ((a / r - ω * r) * gnd ω a r) r := fun r hr => by
    have e1 : HasDerivAt (fun r : ℝ => exp (-(ω / 2 * r ^ 2))) (exp (-(ω / 2 * r ^ 2)) * -(ω * r)) r := by
      exact der ((der_sq r).const_mul (ω / 2)).neg.exp (fun _ => rfl) (by simp only [Pi.neg_apply]; ring)
    have := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hr.ne')).mul e1
    refine der this (fun _ => rfl) ?_
    unfold gnd
    rw [Real.rpow_sub_one hr.ne']; field_simp; ring
  refine ⟨h1, fun r hr => ?_⟩
  have hne := hr.ne'
  have e2 : HasDerivAt (fun r : ℝ => a / r - ω * r) (-(a / r ^ 2) - ω) r := by
    exact der (((hasDerivAt_inv hne).const_mul a).sub ((hasDerivAt_id r).const_mul ω)) (fun s => by simp [div_eq_mul_inv]) (by field_simp)
  refine der (e2.mul (h1 r hr)) (fun _ => rfl) ?_
  field_simp; ring

theorem alive_gnd (ω a : ℝ) : Alive (gnd ω a) := ⟨1, one_pos, by unfold gnd; rw [Real.one_rpow, one_mul]; exact (exp_pos _).ne'⟩

/-- **The tower over a ground state**: one state at every whole number of breaths. -/
theorem tower {ω a : ℝ} (hω : 0 < ω) (ha : 0 ≤ a) : ∀ n : ℕ, ∃ f f1, Eig ω (a * (a - 1)) (ω * (2 * a + 1) + 4 * ω * n) f f1 ∧ Alive f
  | 0 => ⟨_, _, by simpa using eig_gnd ω a, alive_gnd ω a⟩
  | n + 1 => by
    obtain ⟨f, f1, h, hf⟩ := tower hω ha n
    refine ⟨_, _, by convert h.up using 1; push_cast; ring, alive_up ?_ hf h⟩
    have e : (ω * (2 * a + 1) + 4 * ω * n + 2 * ω) ^ 2 - ω ^ 2 * (1 + 4 * (a * (a - 1))) = 8 * ω ^ 2 * ((n + 1) * (2 * n + 2 * a + 1)) := by ring
    rw [e]; positivity

/-- **Nothing in between.** In a class of states that `down` does not leave and where no `M²` is negative, every `M²` is on a tower. -/
theorem on_tower {ω a : ℝ} (hω : 0 < ω) (𝒮 : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop) (hE : ∀ lam f f1, 𝒮 lam f f1 → Eig ω (a * (a - 1)) lam f f1) (hpos : ∀ lam f f1, 𝒮 lam f f1 → Alive f → 0 ≤ lam)
    (hdown : ∀ lam f f1, 𝒮 lam f f1 → 𝒮 (lam - 4 * ω) (up (-ω) lam f f1) (up1 (-ω) (a * (a - 1)) lam f f1)) {lam : ℝ} {f f1 : ℝ → ℝ} (h : 𝒮 lam f f1) (hf : Alive f) :
    ∃ n : ℕ, lam = ω * (2 * a + 1) + 4 * ω * n ∨ lam = ω * (3 - 2 * a) + 4 * ω * n := by
  have key : ∀ (k : ℕ) (lam : ℝ) (f f1 : ℝ → ℝ), lam < 4 * ω * k → 𝒮 lam f f1 → Alive f → ∃ n : ℕ, lam = ω * (2 * a + 1) + 4 * ω * n ∨ lam = ω * (3 - 2 * a) + 4 * ω * n := by
    intro k
    induction k with
    | zero => intro lam f f1 hk hS hA; exact absurd (hpos lam f f1 hS hA) (by simpa using hk)
    | succ k ih =>
      intro lam f f1 hk hS hA
      by_cases hd : Alive (up (-ω) lam f f1)
      · obtain ⟨n, hn⟩ := ih (lam - 4 * ω) _ _ (by push_cast at hk; linarith) (hdown lam f f1 hS) hd
        refine ⟨n + 1, ?_⟩
        rcases hn with hn | hn
        · left; push_cast; linarith
        · right; push_cast; linarith
      · have hc : (lam - 2 * ω) ^ 2 - ω ^ 2 * (1 + 4 * (a * (a - 1))) = 0 := by
          by_contra hne
          refine hd (alive_up (ω := -ω) (g := a * (a - 1)) (lam := lam) ?_ hA (hE lam f f1 hS).neg)
          intro h0; exact hne (by rw [← h0]; ring)
        have h2 : (lam - ω * (2 * a + 1)) * (lam - ω * (3 - 2 * a)) = 0 := by rw [← hc]; ring
        refine ⟨0, ?_⟩
        rcases mul_eq_zero.1 h2 with h3 | h3
        · left; simp; linarith
        · right; simp; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (lam / (4 * ω))
  exact key k lam f f1 (by rw [div_lt_iff₀ (by positivity)] at hk; linarith) h hf

/-- **Every spin and every dimension is a `g`**: the wave `R(r)` of angular momentum `l` in `d` dimensions, times `r^((d-1)/2)`. -/
theorem reduce {ω lam l d : ℝ} {R R1 : ℝ → ℝ} (h1 : ∀ r, 0 < r → HasDerivAt R (R1 r) r) (h2 : ∀ r, 0 < r → HasDerivAt R1 ((l * (l + d - 2) / r ^ 2 + ω ^ 2 * r ^ 2 - lam) * R r - (d - 1) / r * R1 r) r) :
    ∃ f1, Eig ω ((l + (d - 1) / 2) * (l + (d - 1) / 2 - 1)) lam (fun r => r ^ ((d - 1) / 2) * R r) f1 := by
  set p := (d - 1) / 2 with hp
  have hd : d = 2 * p + 1 := by rw [hp]; ring
  have hq : ∀ r, 0 < r → HasDerivAt (fun r : ℝ => r ^ p) (p / r * r ^ p) r := fun r hr => by
    refine der (Real.hasDerivAt_rpow_const (p := p) (Or.inl hr.ne')) (fun _ => rfl) ?_
    rw [Real.rpow_sub_one hr.ne']; ring
  refine ⟨fun r => p / r * r ^ p * R r + r ^ p * R1 r, fun r hr => (hq r hr).mul (h1 r hr), fun r hr => ?_⟩
  have hne := hr.ne'
  have hpr : HasDerivAt (fun r : ℝ => p / r) (-(p / r ^ 2)) r := by
    exact der ((hasDerivAt_inv hne).const_mul p) (fun s => by rw [div_eq_mul_inv]) (by field_simp)
  have := ((hpr.mul (hq r hr)).mul (h1 r hr)).add ((hq r hr).mul (h2 r hr))
  refine der this (fun _ => rfl) ?_
  rw [hd]; simp only [Pi.mul_apply]; field_simp; ring

/-- **A closed line breathes in steps of `8πσ`**: spin `l`, dimension `d`, every number of breaths `n`. -/
theorem breathing {σ l d : ℝ} (hσ : 0 < σ) (hl : 0 ≤ l) (hd : 1 ≤ d) (n : ℕ) : ∃ f f1, Eig (2 * π * σ) ((l + (d - 1) / 2) * (l + (d - 1) / 2 - 1)) (2 * π * σ * (2 * l + d) + 8 * π * σ * n) f f1 ∧ Alive f := by
  obtain ⟨f, f1, h, hf⟩ := tower (ω := 2 * π * σ) (a := l + (d - 1) / 2) (by positivity) (by linarith) n
  exact ⟨f, f1, by convert h using 1; ring, hf⟩

end RH.ClosedLine

end
