import Vendor.Whole.Jan01.ShrinkingPair.SpinlessField
import Vendor.Whole.Jan01.ShrinkingPair.Throat

/-!
# One law behind the numbers for pairs

Tom, 2027-01-02: "so how could you push and connect and prove and force things", and "Yes, go", to one law behind Hawking's number, the charged hole's and the uniform field's.

Each of these waves lives between two ends. At one, the edge, it only turns. At the other it is a sum of powers `x^p`. **Seen from the edge, one full turn about the other end multiplies the wave by `e^(−2πl)`** (`loss l`), where `l` is how much the wave itself turns at the edge, `x^(il)`:

`⟨w, M w⟩ = e^(−2πl) ⟨w, w⟩`, `⟨ , ⟩` what flows, `M` the full turn.

* `half_is_power`: half a turn takes `x^p` to `(−x)^p`, and multiplies it by `e^(iπp)`.
* **`half_is_full`**: what flows after half a turn is what the wave shares with itself after a full turn. For all powers and every flow. **`one_law`**: so if half a turn lowers the flow by `e^(−2πl)`, the law holds.
* Hawking: `hawking_law`, `hawking_number`: one power, `l = ω/κ`, and `N/(1 + N) = e^(−2πl)`, so `N = 1/(e^(2πω/κ) − 1)`.
* The charged hole: `hole_edge`, `hole_after`, **`hole_why`**, `hole_law`. **`hole_number`**: the law and what flows are two equations, and they give `N = (e^(2πu) − e^(−2πu))/(e^(2πL) + e^(−2πu))` (`hole_closed`).
* The electron in a uniform field: `electron_edge`, `electron_after`, `electron_law`, `l = κ²/4`. **`electron_number`**: the chance is the square, `e^(−4πl) = e^(−πκ²)`.
* A particle without spin there: `spinless_edge`, `spinless_after`, `spinless_law`, `l = b/4`. **`spinless_number`**: the square again, and `1 + N` goes on where the electron has `1 − N`.

In a uniform field the powers are powers of `x²`, for the law does not change when `x` is turned to `−x`; a full turn of `x²` is that turn (`full_is_mirror`), from one edge to the other. So there the number is the chance to go from edge to edge, the square of what the law gives. At the hole the number is read at the other end, and the two sizes there are wanted: two equations.

**What it teaches.** The number for pairs is how much a wave loses when it goes round the place it cannot see. Which wave it is enters by `l` alone; which place, by the powers.

**Triviality check.** `half_is_full` is two lines of algebra. What is not is that what flows after half a turn is known from the edge alone: `hole_after`, `electron_after`, `spinless_after`. For the electron this is a second proof of `OneWave.chance`, and no value of `Γ` is in it. That what comes back from a hole is settled by full turns of the wave is known (Castro, Lapan, Maloney and Rodriguez, 2013, arXiv:1304.3781), and Schwinger's exponent as a number of turns round a loop too (Kim, 2014, arXiv:1404.3787, in an approximation). New in the tree, with the four numbers from it, exactly.

**Not here.** That every wave with an edge and powers obeys it: for that the wave must stay simple at the edge through the whole half-turn, and this is shown for these. The electron at the charged hole is in `SpinWave.lean` (`spin_law`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.OneLaw

open Complex Filter Topology Matrix

local macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ## 1. The law -/

/-- What one full turn leaves: `e^(−2πl)`. -/
def loss (l : ℝ) : ℝ := Real.exp (-(2 * Real.pi * l))

section law
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Half a turn about the place where the wave is a sum of the powers `p`. -/
def half (p : ι → ℂ) : Matrix ι ι ℂ := diagonal fun i => cexp (Real.pi * I * p i)

/-- A full turn. -/
def full (p c : ι → ℂ) : ι → ℂ := half p *ᵥ (half p *ᵥ c)

/-- What two waves share. -/
def flow (J : Matrix ι ι ℂ) (c d : ι → ℂ) : ℂ := star c ⬝ᵥ J *ᵥ d

/-- The flow carried through half a turn. -/
def carried (p : ι → ℂ) (J : Matrix ι ι ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => cexp (Real.pi * I * (star (p i) + p j)) * J i j

/-- **What half a turn does to a power.** -/
theorem half_is_power {x : ℝ} (hx : 0 < x) (p : ℂ) : ((-x : ℝ) : ℂ) ^ p = cexp (Real.pi * I * p) * (x : ℂ) ^ p := by
  rw [ofReal_cpow_of_nonpos (by linarith), ofReal_neg, neg_neg, mul_comm]

theorem half_apply (p c : ι → ℂ) (i : ι) : (half p *ᵥ c) i = cexp (Real.pi * I * p i) * c i := mulVec_diagonal _ _ _

theorem full_apply (p c : ι → ℂ) (i : ι) : full p c i = cexp (2 * Real.pi * I * p i) * c i := by
  rw [full, half_apply, half_apply, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

theorem flow_sum (J : Matrix ι ι ℂ) (c d : ι → ℂ) : flow J c d = ∑ i, ∑ j, star (c i) * J i j * d j := by
  simp only [flow, dotProduct, mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply]

/-- **What flows after half a turn is what the wave shares with itself after a full turn.** -/
theorem half_is_full (p : ι → ℂ) (J : Matrix ι ι ℂ) (c d : ι → ℂ) : flow (carried p J) (half p *ᵥ c) (half p *ᵥ d) = flow J c (full p d) := by
  rw [flow_sum, flow_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have k : star (cexp (Real.pi * I * p i)) * cexp (Real.pi * I * (star (p i) + p j)) = cexp (Real.pi * I * p j) := by
    rw [star_def, ← exp_conj, ← Complex.exp_add]
    congr 1
    rw [map_mul, map_mul, conj_ofReal, conj_I]; ring
  rw [half_apply, half_apply, full, half_apply, half_apply, carried, of_apply, star_mul']
  linear_combination (star (c i) * J i j * cexp (Real.pi * I * p j) * d j) * k

/-- Where the powers that flow together add up to one, half a turn turns the flow round. -/
theorem paired {p : ι → ℂ} {J : Matrix ι ι ℂ} (h : ∀ i j, J i j ≠ 0 → star (p i) + p j = 1 ∨ star (p i) + p j = -1) : carried p J = -J := by
  ext i j
  rw [carried, of_apply, neg_apply]
  by_cases h0 : J i j = 0
  · rw [h0, mul_zero, neg_zero]
  · rcases h i j h0 with h1 | h1
    · rw [h1, mul_one, exp_pi_mul_I, neg_one_mul]
    · rw [h1, mul_neg_one, Complex.exp_neg, exp_pi_mul_I, inv_neg, inv_one, neg_one_mul]

/-- **The law.** If half a turn lowers what flows by `e^(−2πl)`, then seen from the edge a full turn multiplies the wave by `e^(−2πl)`. -/
theorem one_law {p c : ι → ℂ} {J : Matrix ι ι ℂ} {l : ℝ} (after : flow (carried p J) (half p *ᵥ c) (half p *ᵥ c) = loss l * flow J c c) : flow J c (full p c) = loss l * flow J c c :=
  (half_is_full p J c c).symm.trans after

end law

theorem flow_two (J : Matrix (Fin 2) (Fin 2) ℂ) (c d : Fin 2 → ℂ) : flow J c d = star (c 0) * J 0 0 * d 0 + star (c 0) * J 0 1 * d 1 + (star (c 1) * J 1 0 * d 0 + star (c 1) * J 1 1 * d 1) := by
  rw [flow_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

theorem star_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [star_def, conj_mul']; push_cast; rfl

/-! ## 2. Hawking's number -/

/-- **Hawking's wave**: one power `x^(iν)`, `ν = ω/κ`. -/
theorem hawking_law (ν : ℝ) (c : Fin 1 → ℂ) : flow 1 c (full (fun _ => (ν : ℂ) * I) c) = loss ν * flow 1 c c := by
  rw [flow_sum, flow_sum]
  simp only [Finset.univ_unique, Finset.sum_singleton, full_apply]
  have e : cexp (2 * Real.pi * I * ((ν : ℂ) * I)) = ((loss ν : ℝ) : ℂ) := by
    rw [loss, ofReal_exp]; congr 1; push_cast; linear_combination (2 * (Real.pi : ℂ) * ν) * I_sq
  rw [e]; ring

/-- **Hawking's number.** The part of the wave that was turned round the edge is `e^(−2πν)` of the other (the two are the transforms of one wave, `modeFT_ratio_norm`), and the two differ by one: so the number is Planck's. -/
theorem hawking_number {ν : ℝ} (hν : 0 < ν) :
    (∀ {k : ℝ}, 0 < k → Tendsto (fun ε : ℝ => ‖RH.GravityLaw.Bogoliubov.modeFT ν ε (-k)‖ ^ 2 / ‖RH.GravityLaw.Bogoliubov.modeFT ν ε k‖ ^ 2) (𝓝[>] 0) (𝓝 (loss ν))) ∧
      ∀ {A B : ℝ}, A - B = 1 → B = loss ν * A → B = 1 / (Real.exp (2 * Real.pi * ν) - 1) := by
  refine ⟨fun {k} hk => (RH.GravityLaw.Bogoliubov.modeFT_ratio_norm hk ν).2, fun {A B} h1 h2 => RH.HawkingRungs.planck_of_bogoliubov hν h1 ?_⟩
  rw [h2, loss, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-! ## 3. The charged hole -/

section hole
open RH.ShrinkingPair.ThroatWave RH.ShrinkingPair.HalfTurn
variable {l u : ℝ}

/-- The powers far out: `x^(1/2 + iu)` goes in, `x^(1/2 − iu)` goes out. -/
def ends (u : ℝ) : Fin 2 → ℂ := ![1 / 2 + (u : ℂ) * I, 1 / 2 - (u : ℂ) * I]

/-- What flows there. -/
def far (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(u : ℂ), 0; 0, -(u : ℂ)]

theorem far_paired (u : ℝ) : carried (ends u) (far u) = -far u := by
  refine paired fun i j h => Or.inl ?_
  fin_cases i <;> fin_cases j
  · show star (1 / 2 + (u : ℂ) * I) + (1 / 2 + (u : ℂ) * I) = 1
    rw [star_def]; simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]; ring
  · exact absurd rfl h
  · exact absurd rfl h
  · show star (1 / 2 - (u : ℂ) * I) + (1 / 2 - (u : ℂ) * I) = 1
    rw [star_def]; simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat, conj_ofReal, conj_I]; ring

/-- **At the edge the wave turns as `x^(il)`**, on both sides of the half-turn. -/
theorem hole_edge (l u : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) : Tendsto (fun x => cexp (ray σ x / 2) * (ray σ x) ^ (-((l : ℂ) * I)) * on l u σ x) atTop (𝓝 (Gamma (aa l u))) := by
  refine (body_far l u hσ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hz := ray_ne hσ hx
  have e : -((l : ℂ) * I) + (pp u + cc l u) = 0 := by rw [pp, cc]; push_cast; ring
  have e1 : cexp (ray σ x / 2) * cexp (-ray σ x / 2) = 1 := by rw [← Complex.exp_add, ← add_div, add_neg_cancel, zero_div, Complex.exp_zero]
  have e2 : (ray σ x) ^ (-((l : ℂ) * I)) * ((ray σ x) ^ pp u * (ray σ x) ^ cc l u) = 1 := by rw [← cpow_add _ _ hz, ← cpow_add _ _ hz, e, cpow_zero]
  rw [on, W, J_body (ray_re σ x).ge hz]
  linear_combination (-(body l u (ray σ x)) * ((ray σ x) ^ (-((l : ℂ) * I)) * ((ray σ x) ^ pp u * (ray σ x) ^ cc l u))) * e1 - body l u (ray σ x) * e2

/-- **After half a turn the flow is turned round and lowered by `e^(−2πl)`.** -/
theorem hole_after (l u : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : flux (on l u (-1)) (on1 l u (-1)) x = -(loss l * flux (on l u 1) (on1 l u 1) y) := by
  rw [on_flux l u (by norm_num) hx, on_flux l u (one_pow 2) hy]
  have e : Real.exp (-1 * (Real.pi * l)) = loss l * Real.exp (1 * (Real.pi * l)) := by rw [loss, ← Real.exp_add]; congr 1; ring
  rw [e]; ring

theorem far_flow (u : ℝ) (c : Fin 2 → ℂ) : flow (far u) c c = ((u * (‖c 0‖ ^ 2 - ‖c 1‖ ^ 2) : ℝ) : ℂ) ∧
    flow (far u) c (full (ends u) c) = ((u * (Real.exp (2 * Real.pi * u) * ‖c 1‖ ^ 2 - Real.exp (-(2 * Real.pi * u)) * ‖c 0‖ ^ 2) : ℝ) : ℂ) := by
  have s0 := star_self (c 0)
  have s1 := star_self (c 1)
  have f0 : far u 0 0 = u ∧ far u 0 1 = 0 ∧ far u 1 0 = 0 ∧ far u 1 1 = -(u : ℂ) := ⟨rfl, rfl, rfl, rfl⟩
  have e0 : cexp (2 * Real.pi * I * ends u 0) = -((Real.exp (-(2 * Real.pi * u)) : ℝ) : ℂ) := by
    show cexp (2 * Real.pi * I * (1 / 2 + (u : ℂ) * I)) = _
    rw [show 2 * (Real.pi : ℂ) * I * (1 / 2 + (u : ℂ) * I) = Real.pi * I + ((-(2 * Real.pi * u) : ℝ) : ℂ) by push_cast; linear_combination (2 * (Real.pi : ℂ) * u) * I_sq, Complex.exp_add, exp_pi_mul_I, ofReal_exp]; ring
  have e1 : cexp (2 * Real.pi * I * ends u 1) = -((Real.exp (2 * Real.pi * u) : ℝ) : ℂ) := by
    show cexp (2 * Real.pi * I * (1 / 2 - (u : ℂ) * I)) = _
    rw [show 2 * (Real.pi : ℂ) * I * (1 / 2 - (u : ℂ) * I) = Real.pi * I + ((2 * Real.pi * u : ℝ) : ℂ) by push_cast; linear_combination (-(2 * (Real.pi : ℂ) * u)) * I_sq, Complex.exp_add, exp_pi_mul_I, ofReal_exp]; ring
  constructor
  · rw [flow_two, f0.1, f0.2.1, f0.2.2.1, f0.2.2.2, ofReal_mul, ofReal_sub, ← s0, ← s1]; ring
  · rw [flow_two, f0.1, f0.2.1, f0.2.2.1, f0.2.2.2, full_apply, full_apply, e0, e1, ofReal_mul, ofReal_sub, ofReal_mul, ofReal_mul, ← s0, ← s1]; ring

/-- The two sizes of `ThroatWave.far_end` are in the balance the law asks for. -/
theorem balance (l : ℝ) (hu : 0 < u) : u * (Real.exp (2 * Real.pi * u) * outs l u - Real.exp (-(2 * Real.pi * u)) * ins l u) = loss l := by
  obtain ⟨pos, h1, h2⟩ := ins_outs l hu
  have X0 := Real.exp_pos (Real.pi * l)
  have Y0 := Real.exp_pos (Real.pi * u)
  have e1 : Real.exp (2 * Real.pi * u) = Real.exp (Real.pi * u) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : loss l = (Real.exp (Real.pi * l) ^ 2)⁻¹ := by rw [loss, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [h1, h2, Real.exp_neg, e1, e2]
  generalize Real.exp (Real.pi * l) = X at *
  generalize Real.exp (Real.pi * u) = Y at *
  have a1 : Y ^ 2 * ((X * Y)⁻¹ * (X / Y + Y / X) / (u * (Y ^ 2 - (Y ^ 2)⁻¹))) - (Y ^ 2)⁻¹ * (Y / X * (X * Y + (X * Y)⁻¹) / (u * (Y ^ 2 - (Y ^ 2)⁻¹))) = ((X ^ 2)⁻¹ * (Y ^ 2 - (Y ^ 2)⁻¹)) / (u * (Y ^ 2 - (Y ^ 2)⁻¹)) := by
    rw [mul_div_assoc', mul_div_assoc', ← sub_div]
    congr 1
    fsr
  rw [a1]
  have := pos.ne'
  generalize Y ^ 2 - (Y ^ 2)⁻¹ = D at *
  have := hu.ne'
  fsr

/-- **The law at a charged hole**, for every wave that is simple at the edge. `c` are its two parts far out. -/
theorem hole_law (hu : 0 < u) {φ φ₁ : ℝ → ℂ} (h : Near l u φ φ₁) (pure : Tendsto (fun x => φ₁ x - I * φ x) atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    ∃ c : Fin 2 → ℂ, Tendsto (goesIn u φ φ₁) (𝓝[>] 0) (𝓝 (‖c 0‖ ^ 2)) ∧ Tendsto (goesOut u φ φ₁) (𝓝[>] 0) (𝓝 (‖c 1‖ ^ 2)) ∧
      flow (far u) c c = (flux φ φ₁ y : ℝ) ∧ flow (far u) c (full (ends u) c) = loss l * flow (far u) c c := by
  obtain ⟨t1, t2, t3⟩ := far_end hu h pure hy
  have F0 : 0 ≤ flux φ φ₁ y := by
    by_cases h0 : φ y = 0
    · rw [flux, h0, star_zero, zero_mul, zero_im]
    · exact (t3 ⟨y, hy, h0⟩).le
  have o0 : 0 < outs l u := by have := (ins_number (-l) hu).1; rwa [neg_neg] at this
  have i0 : 0 < ins l u := by have := ins_sub_outs l hu; have := one_div_pos.2 hu; linarith
  have n : ∀ {r : ℝ}, 0 ≤ r → ‖((√r : ℝ) : ℂ)‖ ^ 2 = r := fun {r} hr => by rw [norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
  refine ⟨![((√(flux φ φ₁ y * ins l u) : ℝ) : ℂ), ((√(flux φ φ₁ y * outs l u) : ℝ) : ℂ)], ?_, ?_, ?_⟩
  · show Tendsto _ _ (𝓝 (‖((√(flux φ φ₁ y * ins l u) : ℝ) : ℂ)‖ ^ 2))
    rwa [n (mul_nonneg F0 i0.le)]
  · show Tendsto _ _ (𝓝 (‖((√(flux φ φ₁ y * outs l u) : ℝ) : ℂ)‖ ^ 2))
    rwa [n (mul_nonneg F0 o0.le)]
  · obtain ⟨f1, f2⟩ := far_flow u ![((√(flux φ φ₁ y * ins l u) : ℝ) : ℂ), ((√(flux φ φ₁ y * outs l u) : ℝ) : ℂ)]
    have c0 : ‖(![((√(flux φ φ₁ y * ins l u) : ℝ) : ℂ), ((√(flux φ φ₁ y * outs l u) : ℝ) : ℂ)] : Fin 2 → ℂ) 0‖ ^ 2 = flux φ φ₁ y * ins l u := n (mul_nonneg F0 i0.le)
    have c1 : ‖(![((√(flux φ φ₁ y * ins l u) : ℝ) : ℂ), ((√(flux φ φ₁ y * outs l u) : ℝ) : ℂ)] : Fin 2 → ℂ) 1‖ ^ 2 = flux φ φ₁ y * outs l u := n (mul_nonneg F0 o0.le)
    rw [c0, c1] at f1 f2
    have g1 : u * (flux φ φ₁ y * ins l u - flux φ φ₁ y * outs l u) = flux φ φ₁ y := by
      have := ins_sub_outs l hu
      rw [← mul_sub, this]; have := hu.ne'; fsr
    have g2 := balance l hu
    rw [g1] at f1
    refine ⟨f1, ?_⟩
    rw [f2, f1, ← ofReal_mul, ← g2]
    congr 1; ring

/-- A part of the wave far out, and the same part after half a turn: the power brings `e^(−2πv)`, and nothing else is left. -/
theorem part_after (hu : 0 < u) {v : ℝ} (hv : v ^ 2 = u ^ 2) {A : ℝ} (h : Tendsto (fun x : ℝ => ‖x * on1 l u 1 x - pp v * on l u 1 x‖ ^ 2 / (4 * u ^ 2 * x)) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun x : ℝ => ‖x * on1 l u (-1) x - pp v * on l u (-1) x‖ ^ 2 / (4 * u ^ 2 * x)) (𝓝[>] 0) (𝓝 (Real.exp (-(2 * Real.pi * v)) * A)) := by
  have hu' := hu.ne'
  have cv : ∀ {σ x : ℝ}, σ ^ 2 = 1 → 0 < x → ‖x * on1 l u σ x - pp v * on l u σ x‖ ^ 2 / (4 * u ^ 2 * x) = ‖P l u v (ray σ x)‖ ^ 2 * Real.exp (σ * (Real.pi * v)) / (2 * u ^ 2) := fun {σ x} hσ hx => by
    rw [part_size hσ hx]
    have := hx.ne'
    field_simp
    ring
  have h1 : Tendsto (fun x : ℝ => 2 * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => 2 * x) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : (0 : ℝ) < x := hx
      show (0 : ℝ) < 2 * x
      linarith
  have d : Tendsto (fun x => ‖P l u v (ray (-1) x)‖ ^ 2 - ‖P l u v (ray 1 x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine ((arc l u hv).comp h1).congr fun x => ?_
    have r1 : ((2 * x : ℝ) : ℂ) * I = ray (-1) x := by rw [ray]; push_cast; ring
    have r2 : -(((2 * x : ℝ) : ℂ) * I) = ray 1 x := by rw [ray]; push_cast; ring
    show ‖P l u v (((2 * x : ℝ) : ℂ) * I)‖ ^ 2 - ‖P l u v (-(((2 * x : ℝ) : ℂ) * I))‖ ^ 2 = _
    rw [r2, r1]
  have lim := (h.const_mul (Real.exp (-(2 * Real.pi * v)))).add (d.mul_const (Real.exp (-1 * (Real.pi * v)) / (2 * u ^ 2)))
  rw [zero_mul, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0 : ℝ) < x := hx
  rw [cv (one_pow 2) hx', cv (by norm_num) hx']
  have e : Real.exp (-(2 * Real.pi * v)) * Real.exp (1 * (Real.pi * v)) = Real.exp (-1 * (Real.pi * v)) := by rw [← Real.exp_add]; congr 1; ring
  rw [← e]; ring

/-- **Why the law holds at the hole.** The wave of `HalfTurn.lean` has the parts `c` on one side and `half c` on the other, what flows on the other side is known from the edge (`hole_after`), and `one_law` does the rest. No size is used. -/
theorem hole_why (l : ℝ) (hu : 0 < u) {c : Fin 2 → ℂ} (h0 : Tendsto (goesIn u (on l u 1) (on1 l u 1)) (𝓝[>] 0) (𝓝 (‖c 0‖ ^ 2))) (h1 : Tendsto (goesOut u (on l u 1) (on1 l u 1)) (𝓝[>] 0) (𝓝 (‖c 1‖ ^ 2))) :
    (Tendsto (goesIn u (on l u (-1)) (on1 l u (-1))) (𝓝[>] 0) (𝓝 (‖(half (ends u) *ᵥ c) 0‖ ^ 2)) ∧ Tendsto (goesOut u (on l u (-1)) (on1 l u (-1))) (𝓝[>] 0) (𝓝 (‖(half (ends u) *ᵥ c) 1‖ ^ 2))) ∧
      flow (far u) c (full (ends u) c) = loss l * flow (far u) c c := by
  have n0 : ‖(half (ends u) *ᵥ c) 0‖ ^ 2 = Real.exp (-(2 * Real.pi * u)) * ‖c 0‖ ^ 2 := by
    rw [half_apply, norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    have : (Real.pi * I * ends u 0).re = -(Real.pi * u) := by
      show (Real.pi * I * (1 / 2 + (u : ℂ) * I)).re = _
      rw [show (Real.pi : ℂ) * I * (1 / 2 + (u : ℂ) * I) = ((-(Real.pi * u) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; linear_combination ((Real.pi : ℂ) * u) * I_sq, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    rw [this]; congr 2; push_cast; ring
  have n1 : ‖(half (ends u) *ᵥ c) 1‖ ^ 2 = Real.exp (-(2 * Real.pi * -u)) * ‖c 1‖ ^ 2 := by
    rw [half_apply, norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    have : (Real.pi * I * ends u 1).re = Real.pi * u := by
      show (Real.pi * I * (1 / 2 - (u : ℂ) * I)).re = _
      rw [show (Real.pi : ℂ) * I * (1 / 2 - (u : ℂ) * I) = ((Real.pi * u : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; linear_combination (-((Real.pi : ℂ) * u)) * I_sq, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
    rw [this]; congr 2; push_cast; ring
  have t0 : Tendsto (goesIn u (on l u (-1)) (on1 l u (-1))) (𝓝[>] 0) (𝓝 (‖(half (ends u) *ᵥ c) 0‖ ^ 2)) := by rw [n0]; exact part_after hu rfl h0
  have t1 : Tendsto (goesOut u (on l u (-1)) (on1 l u (-1))) (𝓝[>] 0) (𝓝 (‖(half (ends u) *ᵥ c) 1‖ ^ 2)) := by rw [n1]; exact part_after hu (neg_sq u) h1
  refine ⟨⟨t0, t1⟩, one_law ?_⟩
  have fl : ∀ {σ : ℝ} {d : Fin 2 → ℂ}, σ ^ 2 = 1 → Tendsto (goesIn u (on l u σ) (on1 l u σ)) (𝓝[>] 0) (𝓝 (‖d 0‖ ^ 2)) → Tendsto (goesOut u (on l u σ) (on1 l u σ)) (𝓝[>] 0) (𝓝 (‖d 1‖ ^ 2)) → flow (far u) d d = ((flux (on l u σ) (on1 l u σ) 1 : ℝ) : ℂ) := fun {σ d} hσ d0 d1 => by
    rw [(far_flow u d).1]
    congr 1
    refine tendsto_nhds_unique ((d0.sub d1).const_mul u) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← flux_split hu.ne' hx]
    exact (on_near l u hσ).flux_kept one_pos hx
  have neg : flow (-far u) (half (ends u) *ᵥ c) (half (ends u) *ᵥ c) = -flow (far u) (half (ends u) *ᵥ c) (half (ends u) *ᵥ c) := by rw [flow, flow, neg_mulVec, dotProduct_neg]
  rw [far_paired, neg, fl (σ := -1) (by norm_num) t0 t1, fl (σ := 1) (one_pow 2) h0 h1, hole_after l u one_pos one_pos]
  push_cast; ring

/-- **The number of the charged hole follows from the law.** What flows and the law are two equations for two sizes, whatever the wave. For a charge `L` that the hole pushes out, `l = −L`. -/
theorem hole_number {L Φ : ℝ} (hu : 0 < u) (hΦ : 0 < Φ) {c : Fin 2 → ℂ} (kept : flow (far u) c c = (Φ : ℝ)) (law : flow (far u) c (full (ends u) c) = loss (-L) * flow (far u) c c) :
    0 < ‖c 1‖ ^ 2 ∧ ‖c 0‖ ^ 2 = (1 + number L u) * ‖c 1‖ ^ 2 := by
  obtain ⟨f1, f2⟩ := far_flow u c
  rw [kept, f2, ← ofReal_mul] at law
  rw [kept] at f1
  have k1 := (ofReal_injective f1).symm
  have k2 := ofReal_injective law
  have e1 : number L u = (Real.exp (2 * Real.pi * u) - Real.exp (-(2 * Real.pi * u))) / (loss (-L) + Real.exp (-(2 * Real.pi * u))) := by
    have m1 : Real.exp (-(2 * (Real.pi * (L - u)))) = loss L * Real.exp (2 * Real.pi * u) := by rw [loss, ← Real.exp_add]; congr 1; ring
    have m2 : Real.exp (-(2 * (Real.pi * (L + u)))) = loss L * Real.exp (-(2 * Real.pi * u)) := by rw [loss, ← Real.exp_add]; congr 1; ring
    have m3 : loss L * loss (-L) = 1 := by rw [loss, loss, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
    have m4 : 0 < loss L := Real.exp_pos _
    rw [number, m1, m2, show (1 : ℝ) + loss L * Real.exp (-(2 * Real.pi * u)) = loss L * (loss (-L) + Real.exp (-(2 * Real.pi * u))) by linear_combination -m3, ← mul_sub, mul_div_mul_left _ _ m4.ne']
  have l0 : 0 < loss (-L) := Real.exp_pos _
  have E0 := Real.exp_pos (-(2 * Real.pi * u))
  have lt : Real.exp (-(2 * Real.pi * u)) < Real.exp (2 * Real.pi * u) := Real.exp_lt_exp.2 (by nlinarith [mul_pos Real.pi_pos hu])
  generalize loss (-L) = z at *
  generalize Real.exp (-(2 * Real.pi * u)) = s at *
  generalize Real.exp (2 * Real.pi * u) = t at *
  generalize ‖c 0‖ ^ 2 = A at *
  generalize ‖c 1‖ ^ 2 = B at *
  have b1 : u * (t - s) * B = (z + s) * Φ := by linear_combination k2 + s * k1
  have a1 : u * (t - s) * A = (z + t) * Φ := by linear_combination k2 + t * k1
  have D0 : 0 < u * (t - s) := mul_pos hu (sub_pos.2 lt)
  refine ⟨?_, mul_left_cancel₀ D0.ne' ?_⟩
  · by_contra h
    have h1 := mul_nonpos_of_nonneg_of_nonpos D0.le (not_lt.1 h)
    rw [b1] at h1
    have := mul_pos (add_pos l0 E0) hΦ
    linarith
  · rw [a1, show u * (t - s) * ((1 + number L u) * B) = (1 + number L u) * (u * (t - s) * B) by ring, b1, e1]
    have := (add_pos l0 E0).ne'
    fsr

/-- The same number, written once: `(e^(2πu) − e^(−2πu))/(e^(2πL) + e^(−2πu))`. -/
theorem hole_closed (L u : ℝ) : number L u = (Real.exp (2 * Real.pi * u) - Real.exp (-(2 * Real.pi * u))) / (Real.exp (2 * Real.pi * L) + Real.exp (-(2 * Real.pi * u))) := by
  have m1 : Real.exp (-(2 * (Real.pi * (L - u)))) = loss L * Real.exp (2 * Real.pi * u) := by rw [loss, ← Real.exp_add]; congr 1; ring
  have m2 : Real.exp (-(2 * (Real.pi * (L + u)))) = loss L * Real.exp (-(2 * Real.pi * u)) := by rw [loss, ← Real.exp_add]; congr 1; ring
  have m3 : loss L * Real.exp (2 * Real.pi * L) = 1 := by rw [loss, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have m4 : 0 < loss L := Real.exp_pos _
  rw [number, m1, m2, show (1 : ℝ) + loss L * Real.exp (-(2 * Real.pi * u)) = loss L * (Real.exp (2 * Real.pi * L) + Real.exp (-(2 * Real.pi * u))) by linear_combination -m3, ← mul_sub, mul_div_mul_left _ _ m4.ne']

end hole

/-! ## 4. The electron in a uniform field -/

section electron
open RH.ShrinkingPair.OneWave
variable {κ : ℝ}

/-- **A full turn of `x²` is the turn of `x` to `−x`**: the even part stays, the odd part changes its sign. -/
theorem full_is_mirror (z w : ℂ) : full ![0, 1 / 2] ![z, w] = ![z, -w] := by
  funext i
  rw [full_apply]
  fin_cases i
  · show cexp (2 * Real.pi * I * 0) * z = z
    rw [mul_zero, Complex.exp_zero, one_mul]
  · show cexp (2 * Real.pi * I * (1 / 2)) * w = -w
    rw [show 2 * (Real.pi : ℂ) * I * (1 / 2) = Real.pi * I by ring, exp_pi_mul_I, neg_one_mul]

/-- The upper part of the electron's wave, for any exponent: `topF κ` at `ex κ`. -/
def top (s : ℂ) (κ x : ℝ) : ℂ := (1 - I) / κ * (turn x * ((1 + I) * x * F s x + F (s + 1) x))

theorem top_edge {s : ℂ} (hs : s.re = 1) (κ : ℝ) : Tendsto (fun x : ℝ => (turn x)⁻¹ * (x : ℂ) ^ (s - 1) * top s κ x) atTop (𝓝 ((1 - I) / κ * ((1 + I) * ((1 + I) ^ (-s) * Gamma s)))) := by
  have r0 : 0 < s.re := by rw [hs]; exact one_pos
  have r1 : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have h1 := (SpinlessField.watson r0).const_mul (1 + I)
  have h2 : Tendsto (fun x : ℝ => (x : ℂ) ^ (s - 1) * F (s + 1) x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 (F_small r1))
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, hs, sub_self, Real.rpow_zero, one_mul]
  have h3 := (h1.add h2).const_mul ((1 - I) / (κ : ℂ))
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have t0 : turn x ≠ 0 := norm_pos_iff.1 (by rw [norm_turn]; exact one_pos)
  have e : (x : ℂ) ^ s = x * (x : ℂ) ^ (s - 1) := by
    have := cpow_add (s - 1) 1 hx'
    rwa [sub_add_cancel, cpow_one, mul_comm] at this
  rw [top, e]
  linear_combination (-((1 - I) / (κ : ℂ) * (x : ℂ) ^ (s - 1) * ((1 + I) * x * F s x + F (s + 1) x))) * inv_mul_cancel₀ t0

/-- **At the edge the electron's wave turns as `(x²)^(−iκ²/4)`.** -/
theorem electron_edge (κ : ℝ) : Tendsto (fun x : ℝ => (turn x)⁻¹ * (x : ℂ) ^ (((κ ^ 2 / 2 : ℝ) : ℂ) * I) * topF κ x) atTop (𝓝 ((1 - I) / κ * ((1 + I) * ((1 + I) ^ (-ex κ) * Gamma (ex κ))))) := by
  have h := top_edge (s := ex κ) (by rw [ex, add_re, one_re, re_ofReal_mul, I_re, mul_zero, add_zero]) κ
  rwa [show ex κ - 1 = ((κ ^ 2 / 2 : ℝ) : ℂ) * I by rw [ex]; ring] at h

/-- How large it is there. -/
theorem top_size {s : ℂ} (hs : s.re = 1) (κ : ℝ) : Tendsto (fun x => ‖top s κ x‖ ^ 2) atTop (𝓝 (4 / κ ^ 2 * (‖((1 : ℂ) + I) ^ (-s)‖ ^ 2 * ‖Gamma s‖ ^ 2))) := by
  have h := (top_edge hs κ).norm.pow 2
  have n1 : ‖(1 : ℂ) - I‖ ^ 2 = 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; simp; norm_num
  have n2 : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; simp; norm_num
  rw [norm_mul, norm_mul, norm_mul, norm_div, mul_pow, mul_pow, mul_pow, div_pow, n1, n2, norm_real, Real.norm_eq_abs, sq_abs, show 2 / κ ^ 2 * (2 * (‖((1 : ℂ) + I) ^ (-s)‖ ^ 2 * ‖Gamma s‖ ^ 2)) = 4 / κ ^ 2 * (‖((1 : ℂ) + I) ^ (-s)‖ ^ 2 * ‖Gamma s‖ ^ 2) by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [norm_mul, norm_mul, norm_inv, norm_turn, inv_one, one_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, hs, sub_self, Real.rpow_zero, one_mul]

/-- **The electron's wave when `x²` has gone half-way round.** One of the two couplings has changed its sign. -/
structure Across (κ : ℝ) (a b : ℝ → ℂ) : Prop where
  top : ∀ x : ℝ, HasDerivAt a (-I * (x * a x - κ * b x)) x
  low : ∀ x : ℝ, HasDerivAt b (-I * (κ * a x - x * b x)) x

/-- So it keeps the difference where the electron keeps the sum. -/
theorem Across.kept {a b : ℝ → ℂ} (h : Across κ a b) (x y : ℝ) : ‖a x‖ ^ 2 - ‖b x‖ ^ 2 = ‖a y‖ ^ 2 - ‖b y‖ ^ 2 := by
  have key : ∀ x, HasDerivAt (fun x => star (a x) * a x - star (b x) * b x) 0 x := fun x => by
    refine (((h.top x).star.mul (h.top x)).sub ((h.low x).star.mul (h.low x))).congr_deriv ?_
    simp only [star_def, map_mul, map_neg, map_sub, conj_ofReal, conj_I]
    ring
  have h1 : star (a x) * a x - star (b x) * b x = star (a y) * a y - star (b y) * b y := is_const_of_deriv_eq_zero (fun x => (key x).differentiableAt) (fun x => (key x).deriv) x y
  rw [star_self, star_self, star_self, star_self, ← ofReal_sub, ← ofReal_sub] at h1
  exact ofReal_injective h1

theorem across (hκ : κ ≠ 0) : Across κ (top ((starRingEnd ℂ) (ex κ)) κ) fun x => turn x * F ((starRingEnd ℂ) (ex κ)) x := by
  obtain ⟨r0, r1⟩ := ex_re κ
  have s0 : 0 < ((starRingEnd ℂ) (ex κ)).re := by rwa [conj_re]
  have s1 : 0 < ((starRingEnd ℂ) (ex κ) + 1).re := by rwa [add_re, conj_re, ← add_re]
  have hk : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ
  have hc : (1 - I) / (κ : ℂ) * (1 + I) = 2 / κ := by
    rw [div_mul_eq_mul_div]; congr 1; linear_combination -I_sq
  have hs : 2 / (κ : ℂ) * (1 - (starRingEnd ℂ) (ex κ)) = I * κ := by
    rw [ex, map_add, map_one, map_mul, conj_ofReal, conj_I]; push_cast; field_simp; ring
  generalize (starRingEnd ℂ) (ex κ) = s at *
  constructor
  · intro x
    have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
    have hP := F_parts s0 x
    have dG : HasDerivAt (fun y : ℝ => (1 + I) * y * F s y + F (s + 1) y) ((1 + I) * 1 * F s x + (1 + I) * x * (-(1 + I) * F (s + 1) x) + -(1 + I) * F (s + 1 + 1) x) x := ((h2.const_mul (1 + I)).mul (F_deriv s0 x)).add (F_deriv s1 x)
    have dT : HasDerivAt (fun y : ℝ => turn y * ((1 + I) * y * F s y + F (s + 1) y)) (turn x * (-(I * x)) * ((1 + I) * x * F s x + F (s + 1) x) + turn x * ((1 + I) * 1 * F s x + (1 + I) * x * (-(1 + I) * F (s + 1) x) + -(1 + I) * F (s + 1 + 1) x)) x := (turn_deriv x).mul dG
    refine (dT.const_mul ((1 - I) / (κ : ℂ))).congr_deriv ?_
    rw [top]
    linear_combination (turn x * (1 - s) * F s x) * hc + (turn x * F s x) * hs + ((1 - I) / κ * (1 + I) * turn x) * hP
  · intro x
    refine ((turn_deriv x).mul (F_deriv s0 x)).congr_deriv ?_
    have h3 : (κ : ℂ) * top s κ x = (1 - I) * (turn x * ((1 + I) * x * F s x + F (s + 1) x)) := by rw [top]; field_simp
    rw [h3]
    linear_combination (-(turn x * F (s + 1) x) - I * x * turn x * F s x) * I_sq

/-- **After half a turn the electron's flow is lowered by `e^(−2πl)`, `l = κ²/4`.** What flows is read at the edge on both sides; no value of `Γ` is used. -/
theorem electron_after (hκ : κ ≠ 0) : ‖topF κ 0‖ ^ 2 - ‖lowF κ 0‖ ^ 2 = loss (κ ^ 2 / 4) * (‖topF κ 0‖ ^ 2 + ‖lowF κ 0‖ ^ 2) ∧ 0 < ‖topF κ 0‖ ^ 2 + ‖lowF κ 0‖ ^ 2 := by
  obtain ⟨r0, r1⟩ := ex_re κ
  have e1 : (ex κ).re = 1 := by rw [ex, add_re, one_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have e2 : (ex κ).im = κ ^ 2 / 2 := by rw [ex, add_im, one_im, im_ofReal_mul, I_im, mul_one, zero_add]
  -- what flows before
  have t1 : Tendsto (fun x => ‖topF κ x‖ ^ 2) atTop (𝓝 (4 / κ ^ 2 * (‖((1 : ℂ) + I) ^ (-ex κ)‖ ^ 2 * ‖Gamma (ex κ)‖ ^ 2))) := top_size e1 κ
  have t2 := (tendsto_zero_iff_norm_tendsto_zero.1 (low_small κ)).pow 2
  have N : ‖topF κ 0‖ ^ 2 + ‖lowF κ 0‖ ^ 2 = 4 / κ ^ 2 * (‖((1 : ℂ) + I) ^ (-ex κ)‖ ^ 2 * ‖Gamma (ex κ)‖ ^ 2) := by
    have h := t1.add t2
    rw [zero_pow two_ne_zero, add_zero] at h
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun x => share_kept (special hκ) 0 x) h
  -- what flows after
  have t3 := top_size (s := (starRingEnd ℂ) (ex κ)) (by rw [conj_re, e1]) κ
  have t4 : Tendsto (fun x => ‖turn x * F ((starRingEnd ℂ) (ex κ)) x‖ ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.1 (F_small (s := (starRingEnd ℂ) (ex κ)) (by rwa [conj_re]))).pow 2
    rw [zero_pow two_ne_zero] at h
    exact h.congr fun x => by rw [norm_mul, norm_turn, one_mul]
  have z1 : ‖top ((starRingEnd ℂ) (ex κ)) κ 0‖ = ‖topF κ 0‖ := by
    have a1 : (starRingEnd ℂ) (ex κ) + 1 = (starRingEnd ℂ) (ex κ + 1) := by rw [map_add, map_one]
    rw [top, topF, a1, SpinlessField.conj_zero r1, ofReal_zero, mul_zero, zero_mul, zero_add, zero_mul, zero_add, norm_mul, norm_mul, norm_conj, norm_mul, norm_mul]
  have z2 : ‖turn 0 * F ((starRingEnd ℂ) (ex κ)) 0‖ = ‖lowF κ 0‖ := by rw [lowF, SpinlessField.conj_zero r0, norm_mul, norm_conj, norm_mul]
  have M : ‖topF κ 0‖ ^ 2 - ‖lowF κ 0‖ ^ 2 = 4 / κ ^ 2 * (‖((1 : ℂ) + I) ^ (-(starRingEnd ℂ) (ex κ))‖ ^ 2 * ‖Gamma ((starRingEnd ℂ) (ex κ))‖ ^ 2) := by
    have h := t3.sub t4
    rw [sub_zero] at h
    rw [← z1, ← z2]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (across hκ).kept 0 x) h
  refine ⟨?_, ?_⟩
  · rw [M, N, SpinlessField.tilt_conj, Gamma_conj, norm_conj, e2, loss, show -(2 * Real.pi * (κ ^ 2 / 4)) = -(Real.pi * (κ ^ 2 / 2)) by ring]; ring
  · rw [N]
    have g := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos r0)
    have n1 := SpinlessField.eighth.2.2
    have p : 0 < ‖((1 : ℂ) + I) ^ (-ex κ)‖ := norm_pos_iff.2 (by rw [Ne, cpow_eq_zero_iff]; exact fun h => n1 h.1)
    have := pow_pos (abs_pos.2 hκ) 2
    rw [sq_abs] at this
    positivity

theorem electron_half (z w : ℂ) : flow (carried ![0, 1 / 2] 1) (half ![0, 1 / 2] *ᵥ ![z, w]) (half ![0, 1 / 2] *ᵥ ![z, w]) = ((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
  have q1 : cexp (Real.pi * I * (1 / 2)) = I := by
    rw [show (Real.pi : ℂ) * I * (1 / 2) = Real.pi / 2 * I by ring, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
  have c0 : carried ![0, 1 / 2] (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
    show cexp (Real.pi * I * (star (0 : ℂ) + 0)) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
    rw [star_zero, add_zero, mul_zero, Complex.exp_zero, one_apply_eq, mul_one]
  have c1 : carried ![0, 1 / 2] (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    show _ * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0
    rw [one_apply_ne (by decide), mul_zero]
  have c2 : carried ![0, 1 / 2] (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    show _ * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    rw [one_apply_ne (by decide), mul_zero]
  have c3 : carried ![0, 1 / 2] (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -1 := by
    show cexp (Real.pi * I * (star (1 / 2 : ℂ) + 1 / 2)) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -1
    have : star (1 / 2 : ℂ) + 1 / 2 = 1 := by rw [star_def, map_div₀, map_one, map_ofNat]; norm_num
    rw [this, mul_one, exp_pi_mul_I, one_apply_eq, mul_one]
  have h0 : (half ![0, 1 / 2] *ᵥ ![z, w]) 0 = z := by
    rw [half_apply]
    show cexp (Real.pi * I * 0) * z = z
    rw [mul_zero, Complex.exp_zero, one_mul]
  have h1 : (half ![0, 1 / 2] *ᵥ ![z, w]) 1 = I * w := by
    rw [half_apply]
    show cexp (Real.pi * I * (1 / 2)) * w = I * w
    rw [q1]
  rw [flow_two, c0, c1, c2, c3, h0, h1, star_mul', ofReal_sub, ← star_self, ← star_self, star_def, conj_I]
  linear_combination ((starRingEnd ℂ) w * w) * I_sq

/-- **The law for the electron**, `l = κ²/4`. The flow is the whole of the wave, and its two parts in the middle are the even and the odd one. -/
theorem electron_law (hκ : κ ≠ 0) : flow 1 ![topF κ 0, lowF κ 0] (full ![0, 1 / 2] ![topF κ 0, lowF κ 0]) = loss (κ ^ 2 / 4) * flow 1 ![topF κ 0, lowF κ 0] ![topF κ 0, lowF κ 0] := by
  refine one_law ?_
  have k : flow 1 ![topF κ 0, lowF κ 0] ![topF κ 0, lowF κ 0] = ((‖topF κ 0‖ ^ 2 + ‖lowF κ 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [flow_two, one_apply_eq, one_apply_eq, one_apply_ne (by decide), one_apply_ne (by decide), ofReal_add, ← star_self, ← star_self]
    show star (topF κ 0) * 1 * topF κ 0 + star (topF κ 0) * 0 * lowF κ 0 + (star (lowF κ 0) * 0 * topF κ 0 + star (lowF κ 0) * 1 * lowF κ 0) = _
    ring
  rw [electron_half, k, (electron_after hκ).1, ofReal_mul]

theorem loss_sq (l : ℝ) : loss l ^ 2 = Real.exp (-(4 * Real.pi * l)) := by rw [loss, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- **The electron's number is the square of what the law gives**: from one edge to the other. This proves `OneWave.chance` once more, without Euler's product. -/
theorem electron_number (hκ : κ ≠ 0) {a b : ℝ → ℂ} (h : Wave κ a b) (hb : Tendsto b atBot (𝓝 0)) :
    Tendsto (fun x => ‖a x‖ ^ 2) atTop (𝓝 ((‖a 0‖ ^ 2 + ‖b 0‖ ^ 2) * loss (κ ^ 2 / 4) ^ 2)) ∧ Tendsto (fun x => ‖b x‖ ^ 2) atTop (𝓝 ((‖a 0‖ ^ 2 + ‖b 0‖ ^ 2) * (1 - loss (κ ^ 2 / 4) ^ 2))) ∧ loss (κ ^ 2 / 4) ^ 2 = Real.exp (-(Real.pi * κ ^ 2)) := by
  obtain ⟨law, N0⟩ := electron_after hκ
  have key := of_special h hb (special hκ) (low_small κ) rfl N0
  rw [law, mul_div_assoc, div_self N0.ne', mul_one] at key
  refine ⟨key, ?_, by rw [loss_sq]; congr 1; ring⟩
  have h1 := (tendsto_const_nhds (x := ‖a 0‖ ^ 2 + ‖b 0‖ ^ 2)).sub key
  rw [← mul_one_sub] at h1
  exact h1.congr fun x => by linarith [share_kept h x 0]

end electron

/-! ## 5. Without spin -/

section spinless
open RH.ShrinkingPair.SpinlessField RH.ShrinkingPair.OneWave
variable {b : ℝ}

/-- What flows in a wave and its slope. -/
def charges : Matrix (Fin 2) (Fin 2) ℂ := !![0, I / 2; -(I / 2), 0]

/-- The powers of `x²`, of the wave as it is when `x²` is the distance; less than zero, for it is turned the other way. -/
def sides : Fin 2 → ℂ := ![-(1 / 4), -(3 / 4)]

theorem charges_paired : carried sides charges = -charges := by
  refine paired fun i j h => Or.inr ?_
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · show star (-(1 / 4) : ℂ) + -(3 / 4) = -1
    rw [star_def]; simp only [map_neg, map_div₀, map_one, map_ofNat]; norm_num
  · show star (-(3 / 4) : ℂ) + -(1 / 4) = -1
    rw [star_def]; simp only [map_neg, map_div₀, map_one, map_ofNat]; norm_num
  · exact absurd rfl h

/-- A full turn of `x²` is the turn of `x` to `−x`, and a factor `−i` for the distance. -/
theorem full_sides (z w : ℂ) : full sides ![z, w] = (-I) • ![z, -w] := by
  have q1 : cexp (Real.pi / 2 * I) = I := by rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
  funext i
  rw [full_apply]
  fin_cases i
  · show cexp (2 * Real.pi * I * -(1 / 4)) * z = -I * z
    rw [show 2 * (Real.pi : ℂ) * I * -(1 / 4) = -(Real.pi / 2 * I) by ring, Complex.exp_neg, q1, inv_I]
  · show cexp (2 * Real.pi * I * -(3 / 4)) * w = -I * -w
    rw [show 2 * (Real.pi : ℂ) * I * -(3 / 4) = -(Real.pi * I) + -(Real.pi / 2 * I) by ring, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, q1, exp_pi_mul_I, inv_I]
    norm_num

/-- **At the edge the wave turns as `(x²)^(−ib/4)`.** -/
theorem spinless_edge (b : ℝ) : Tendsto (fun x : ℝ => (turn x)⁻¹ * (x : ℂ) ^ (1 / 2 + ((b / 2 : ℝ) : ℂ) * I) * f b x) atTop (𝓝 ((1 + I) ^ (-sp b) * Gamma (sp b))) := by
  refine (watson (sp_pos b).1).congr fun x => ?_
  have t0 : turn x ≠ 0 := norm_pos_iff.1 (by rw [norm_turn]; exact one_pos)
  show (x : ℂ) ^ sp b * F (sp b) x = (turn x)⁻¹ * (x : ℂ) ^ sp b * f b x
  rw [f]
  linear_combination (-((x : ℂ) ^ sp b * F (sp b) x)) * inv_mul_cancel₀ t0

/-- **Half a turn takes the wave for `b` to the wave for `−b`**, turned over. -/
theorem spinless_half (b : ℝ) : half sides *ᵥ ![f b 0, f1 b 0] = cexp (-(Real.pi / 4 * I)) • ![star (f (-b) 0), star (f1 (-b) 0)] := by
  obtain ⟨z1, z2⟩ := flip_zero b
  have q1 : cexp (Real.pi / 2 * I) = I := by rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
  rw [z1, z2, star_star, star_mul', star_star]
  funext i
  rw [half_apply]
  fin_cases i
  · show cexp (Real.pi * I * -(1 / 4)) * f b 0 = cexp (-(Real.pi / 4 * I)) * f b 0
    congr 2; ring
  · show cexp (Real.pi * I * -(3 / 4)) * f1 b 0 = cexp (-(Real.pi / 4 * I)) * (star I * f1 b 0)
    rw [show (Real.pi : ℂ) * I * -(3 / 4) = -(Real.pi / 4 * I) + -(Real.pi / 2 * I) by ring, Complex.exp_add, Complex.exp_neg (Real.pi / 2 * I), q1, inv_I, star_def, conj_I, mul_assoc]

theorem flow_charges (z w : ℂ) : flow charges ![z, w] ![z, w] = (((-(star z * w).im : ℝ)) : ℂ) := by
  have f0 : charges 0 0 = 0 ∧ charges 0 1 = I / 2 ∧ charges 1 0 = -(I / 2) ∧ charges 1 1 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  rw [flow_two, f0.1, f0.2.1, f0.2.2.1, f0.2.2.2]
  show star z * 0 * z + star z * (I / 2) * w + (star w * -(I / 2) * z + star w * 0 * w) = _
  have h := sub_conj (star z * w)
  rw [map_mul, star_def, conj_conj] at h
  rw [star_def]
  push_cast at h ⊢
  linear_combination (I / 2) * h + (((starRingEnd ℂ) z * w).im : ℂ) * I_sq

/-- **After half a turn the flow is lowered by `e^(−2πl)`, `l = b/4`.** -/
theorem spinless_after (b : ℝ) : flow (carried sides charges) (half sides *ᵥ ![f b 0, f1 b 0]) (half sides *ᵥ ![f b 0, f1 b 0]) = loss (b / 4) * flow charges ![f b 0, f1 b 0] ![f b 0, f1 b 0] := by
  have k : ∀ b, flow charges ![f b 0, f1 b 0] ![f b 0, f1 b 0] = ((q b : ℝ) : ℂ) := fun b => by rw [flow_charges, ← charge_f b 0]; rfl
  have l0 : loss (b / 4) * q b = q (-b) := by rw [q_flip, loss]; congr 2; ring
  have one : star (cexp (-(Real.pi / 4 * I))) * cexp (-(Real.pi / 4 * I)) = 1 := by
    rw [star_self, show -((Real.pi : ℂ) / 4 * I) = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]; norm_num
  have same : ∀ v : Fin 2 → ℂ, flow (-charges) (cexp (-(Real.pi / 4 * I)) • v) (cexp (-(Real.pi / 4 * I)) • v) = -flow charges v v := fun v => by
    rw [flow, flow, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, star_def, ← star_def, one, one_smul, neg_mulVec, dotProduct_neg]
  rw [charges_paired, spinless_half, same, flow_charges, k, ← ofReal_mul, l0, ← charge_f (-b) 0, charge, star_star, ← ofReal_neg]
  congr 1
  simp only [star_def, mul_im, conj_re, conj_im]
  ring

/-- **The law for a particle without spin**, `l = b/4`. -/
theorem spinless_law (b : ℝ) : flow charges ![f b 0, f1 b 0] (full sides ![f b 0, f1 b 0]) = loss (b / 4) * flow charges ![f b 0, f1 b 0] ![f b 0, f1 b 0] := one_law (spinless_after b)

/-- **The number without spin is the square of what the law gives.** Of a wave that goes only forward in time at first, `loss²` comes to go backward, and `1 + loss²` goes on. -/
theorem spinless_number {φ φ₁ : ℝ → ℂ} (h : Flat b φ φ₁) (start : Tendsto (back φ φ₁) atBot (𝓝 0)) :
    Tendsto (back φ φ₁) atTop (𝓝 (loss (b / 4) ^ 2 * charge φ φ₁ 0)) ∧ Tendsto (ahead φ φ₁) atTop (𝓝 ((1 + loss (b / 4) ^ 2) * charge φ φ₁ 0)) := by
  have e : loss (b / 4) ^ 2 = Real.exp (-(Real.pi * b)) := by rw [loss_sq]; congr 1; ring
  rw [e]; exact no_spin h start

end spinless

end RH.ShrinkingPair.OneLaw

end

#print axioms RH.ShrinkingPair.OneLaw.half_is_full
#print axioms RH.ShrinkingPair.OneLaw.one_law
#print axioms RH.ShrinkingPair.OneLaw.hawking_law
#print axioms RH.ShrinkingPair.OneLaw.hawking_number
#print axioms RH.ShrinkingPair.OneLaw.hole_edge
#print axioms RH.ShrinkingPair.OneLaw.hole_after
#print axioms RH.ShrinkingPair.OneLaw.hole_why
#print axioms RH.ShrinkingPair.OneLaw.hole_law
#print axioms RH.ShrinkingPair.OneLaw.hole_number
#print axioms RH.ShrinkingPair.OneLaw.hole_closed
#print axioms RH.ShrinkingPair.OneLaw.electron_edge
#print axioms RH.ShrinkingPair.OneLaw.electron_after
#print axioms RH.ShrinkingPair.OneLaw.electron_law
#print axioms RH.ShrinkingPair.OneLaw.electron_number
#print axioms RH.ShrinkingPair.OneLaw.spinless_edge
#print axioms RH.ShrinkingPair.OneLaw.spinless_after
#print axioms RH.ShrinkingPair.OneLaw.spinless_law
#print axioms RH.ShrinkingPair.OneLaw.spinless_number
