import Vendor.Whole.Jan01.ShrinkingPair.SpinWave
import Vendor.Whole.Jan01.ShrinkingPair.DiracRest

/-!
# Electrons from a charged hole, exactly

Tom, 2027-01-02: "Yes, go", to the electron at the charged hole. `Throat.lean` has the number of pairs for a particle without spin, in the space at the edge of a hole with as much charge as mass. Here it is for Dirac's electron. `ħ = c = G = 1`.

* `Spun`: how an electron's wave turns: with the whole number `k = j + 1/2 = 1, 2, 3, …` and a hand `s = ±1`. `spun_up`, `spun_down`: there is one for every `k` and both hands.
* **`hole_dirac`**: in the space at the edge Dirac's equation is the wave of `SpinWave.lean`, with `L = qM` and `ν = k + i s mM`.
* **`hole_makes_electrons`**: so of a wave with energy below zero at the edge that only falls in, `1 − N` comes back, **`N = (e^(2πu) − e^(−2πu))/(e^(2πqM) − e^(−2πu))`**, `u² = (qM)² − (mM)² − k²`.
* **`forced`**, `field_exists`, **`electrons_from_nothing`**: and `N` is the number of pairs when nothing is sent, since what returns is an electron, with the electron's exchange rule.
* `border`, `large_hole`: the charge must be more than the mass, and then every large hole does it. **`flat_limit`**: for a large hole it is the electron's chance in a uniform field. **`rate_there`**: the pairs for each time.

**What it teaches.** A hole gives back more of a wave without spin than it was sent, and less of an electron's. Both make pairs. What differs is the exchange rule: `|A|² − |B|² = 1` there and `|A|² + |B|² = 1` here, so the pairs are what comes back too much in the one case, and what is missing in the other.

**Put in.** The space at the edge in place of the whole hole. The electrons do not act on each other. That what comes out of the edge at this frequency has the other charge, as in `CountsPairs.lean`. In the rate: `2k` ways to lie for each `k` and hand, and waves `2π/T` apart.

**Not here.** That the waves with these `k` and hands are all there are. Holes with less charge than mass.

**Triviality check.** Chen, Sun and Tang, 2015 (arXiv:1510.00141), for the number. New in the tree: from Dirac's operator in the metric to the number.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.ElectronHole

open Complex Filter Topology Matrix RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised RH.ShrinkingPair.Weyl RH.ShrinkingPair.StaticLight RH.ShrinkingPair.Balanced RH.ShrinkingPair.SmallMoves RH.ShrinkingPair.ThroatWave RH.ShrinkingPair.Throat RH.ShrinkingPair.DiracRest RH.ShrinkingPair.SpinWave

local notation "pd" => coordPartial

local macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ## 1. Slopes -/

section slopes

theorem pd_sum {n : ℕ} {ι : Type*} [Fintype ι] {f : ι → Coord n → ℂ} {y : Coord n} (hf : ∀ k, DifferentiableAt ℝ (f k) y) (i : Fin n) : pd i (fun q => ∑ k, f k q) y = ∑ k, pd i (f k) y := by
  unfold coordPartial
  rw [fderiv_fun_sum fun k _ => hf k]
  simp

theorem coord_slope (i j : Fin 3) (y : Coord 3) : DifferentiableAt ℝ (fun y : Coord 3 => ((y i : ℝ) : ℂ)) y ∧ pd j (fun y : Coord 3 => ((y i : ℝ) : ℂ)) y = if i = j then 1 else 0 := by
  have h : HasFDerivAt (fun y : Coord 3 => ((y i : ℝ) : ℂ)) (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) y := ofRealCLM.hasFDerivAt.comp y (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  rw [coordPartial, h.fderiv]
  show (((Pi.single j 1 : Coord 3) i : ℝ) : ℂ) = _
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem pd_radial {f : ℝ → ℂ} {f₁ : ℂ} {y : Coord 3} (hy : y ≠ 0) (hf : HasDerivAt f f₁ (radius y)) (i : Fin 3) : DifferentiableAt ℝ (fun z => f (radius z)) y ∧ pd i (fun z => f (radius z)) y = ((y i / radius y : ℝ) : ℂ) * f₁ := by
  have dr : DifferentiableAt ℝ radius y := (contDiffAt_radius hy).differentiableAt (by norm_num)
  refine ⟨hf.differentiableAt.comp y dr, ?_⟩
  rw [coordPartial_comp hf.differentiableAt dr, coordPartial_radius hy, hf.deriv, real_smul]

end slopes

/-! ## 2. How an electron's wave turns -/

section turning
variable {α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ} {β : Matrix (Fin 4) (Fin 4) ℂ}

/-- The spin along the direction of `y`. -/
def toward (α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (y : Coord 3) : Matrix (Fin 4) (Fin 4) ℂ := ∑ i, (y i : ℂ) • α i

/-- **A turning wave of an electron**: a function of the direction alone, with the whole number `k = j + 1/2` and the hand `s`. -/
structure Spun (α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (β : Matrix (Fin 4) (Fin 4) ℂ) (k : ℕ) (s : ℝ) (Ω : Coord 3 → Fin 4 → ℂ) : Prop where
  smooth : ∀ y, y ≠ 0 → ∀ t, DifferentiableAt ℝ (fun y => Ω y t) y
  along : ∀ y, y ≠ 0 → ∑ j, (y j : ℂ) • grad j Ω y = 0
  hand : ∀ y, β *ᵥ Ω y = (s : ℂ) • Ω y
  turns : ∀ y, y ≠ 0 → ∑ j, α j *ᵥ grad j Ω y = ((-((k - 1) / radius y ^ 2) : ℝ) : ℂ) • (toward α y *ᵥ Ω y)

theorem radius_sum (y : Coord 3) : (y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 + (y 2 : ℂ) ^ 2 = (radius y : ℂ) ^ 2 := by
  have : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = radius y ^ 2 := (Real.sq_sqrt (by positivity)).symm
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this

theorem toward_sq (Di : ElectronWave.IsDirac α β) (y : Coord 3) : toward α y * toward α y = ((radius y : ℂ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have a01 := Di.antiα 0 1 (by decide)
  have a02 := Di.antiα 0 2 (by decide)
  have a12 := Di.antiα 1 2 (by decide)
  rw [← radius_sum, toward, Fin.sum_univ_three]
  simp only [mul_add, add_mul, smul_mul_smul_comm, Di.sqα, a01, a02, a12]
  module

theorem swap_toward (Di : ElectronWave.IsDirac α β) (y : Coord 3) (j : Fin 3) : α j * toward α y = -(toward α y * α j) + (2 * (y j : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have a01 := Di.antiα 0 1 (by decide)
  have a02 := Di.antiα 0 2 (by decide)
  have a12 := Di.antiα 1 2 (by decide)
  rw [toward, Fin.sum_univ_three]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  fin_cases j
  · show (y 0 : ℂ) • (α 0 * α 0) + (y 1 : ℂ) • (α 0 * α 1) + (y 2 : ℂ) • (α 0 * α 2) = -((y 0 : ℂ) • (α 0 * α 0) + (y 1 : ℂ) • (α 1 * α 0) + (y 2 : ℂ) • (α 2 * α 0)) + (2 * (y 0 : ℂ)) • 1
    rw [Di.sqα, a01, a02]; module
  · show (y 0 : ℂ) • (α 1 * α 0) + (y 1 : ℂ) • (α 1 * α 1) + (y 2 : ℂ) • (α 1 * α 2) = -((y 0 : ℂ) • (α 0 * α 1) + (y 1 : ℂ) • (α 1 * α 1) + (y 2 : ℂ) • (α 2 * α 1)) + (2 * (y 1 : ℂ)) • 1
    rw [Di.sqα, a01, a12]; module
  · show (y 0 : ℂ) • (α 2 * α 0) + (y 1 : ℂ) • (α 2 * α 1) + (y 2 : ℂ) • (α 2 * α 2) = -((y 0 : ℂ) • (α 0 * α 2) + (y 1 : ℂ) • (α 1 * α 2) + (y 2 : ℂ) • (α 2 * α 2)) + (2 * (y 2 : ℂ)) • 1
    rw [Di.sqα, a02, a12]; module

theorem hand_toward (Di : ElectronWave.IsDirac α β) (y : Coord 3) (v : Fin 4 → ℂ) : β *ᵥ (toward α y *ᵥ v) = -(toward α y *ᵥ (β *ᵥ v)) := by
  have e : β * toward α y = -(toward α y * β) := by
    rw [toward, Fin.sum_univ_three]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Di.antiβ]
    module
  rw [mulVec_mulVec, e, neg_mulVec, mulVec_mulVec]

/-- The slope of a turning wave times a function of the distance. -/
theorem grad_radial {f : ℝ → ℂ} {f₁ : ℂ} {y : Coord 3} (hy : y ≠ 0) (hf : HasDerivAt f f₁ (radius y)) {Ω : Coord 3 → Fin 4 → ℂ} (hΩ : ∀ t, DifferentiableAt ℝ (fun y => Ω y t) y) (j : Fin 3) :
    grad j (fun y => f (radius y) • Ω y) y = (((y j / radius y : ℝ) : ℂ) * f₁) • Ω y + f (radius y) • grad j Ω y := by
  funext t
  show pd j (fun y => f (radius y) * Ω y t) y = _
  rw [pd_mul (pd_radial hy hf j).1 (hΩ t), (pd_radial hy hf j).2, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, grad]; ring

theorem toward_diff {Ω : Coord 3 → Fin 4 → ℂ} {y : Coord 3} (hΩ : ∀ t, DifferentiableAt ℝ (fun y => Ω y t) y) (t : Fin 4) : DifferentiableAt ℝ (fun y => (toward α y *ᵥ Ω y) t) y ∧ ∀ j, grad j (fun y => toward α y *ᵥ Ω y) y t = (α j *ᵥ Ω y + toward α y *ᵥ grad j Ω y) t := by
  have e : (fun y => (toward α y *ᵥ Ω y) t) = fun y => ∑ i, (y i : ℂ) * ∑ r, α i t r * Ω y r := funext fun y => by
    rw [toward, sum_mulVec, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec]; rfl
  have d1 : ∀ i, DifferentiableAt ℝ (fun y => ∑ r, α i t r * Ω y r) y := fun i => DifferentiableAt.fun_sum fun r _ => (hΩ r).const_mul _
  have d2 : ∀ i, DifferentiableAt ℝ (fun y : Coord 3 => (y i : ℂ) * ∑ r, α i t r * Ω y r) y := fun i => (coord_slope i 0 y).1.fun_mul (d1 i)
  refine ⟨by rw [e]; exact DifferentiableAt.fun_sum fun i _ => d2 i, fun j => ?_⟩
  have s1 : ∀ i, pd j (fun y => ∑ r, α i t r * Ω y r) y = ∑ r, α i t r * grad j Ω y r := fun i => by
    rw [pd_sum fun r => (hΩ r).const_mul _]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pd_mul (differentiableAt_const _) (hΩ r), coordPartial_const, mul_zero, add_zero]; rfl
  show pd j (fun y => (toward α y *ᵥ Ω y) t) y = _
  rw [e, pd_sum d2]
  have s2 : ∀ i, pd j (fun y : Coord 3 => (y i : ℂ) * ∑ r, α i t r * Ω y r) y = (y i : ℂ) * ∑ r, α i t r * grad j Ω y r + (∑ r, α i t r * Ω y r) * if i = j then 1 else 0 := fun i => by
    rw [pd_mul (coord_slope i j y).1 (d1 i), s1, (coord_slope i j y).2]
  simp only [s2]
  rw [Finset.sum_add_distrib, Pi.add_apply, add_comm]
  congr 1
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl
  · rw [toward, sum_mulVec, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec]; rfl

/-- **What the spin makes of a turning wave**, turned over by the spin along the distance. -/
theorem Spun.turned (Di : ElectronWave.IsDirac α β) {k : ℕ} {s : ℝ} {Ω : Coord 3 → Fin 4 → ℂ} (hΩ : Spun α β k s Ω) {y : Coord 3} (hy : y ≠ 0) : ∑ j, α j *ᵥ grad j (fun y => toward α y *ᵥ Ω y) y = ((k : ℂ) + 2) • Ω y := by
  have rc : (radius y : ℂ) ≠ 0 := ofReal_ne_zero.2 (radius_ne hy)
  have e1 : ∀ j, grad j (fun y => toward α y *ᵥ Ω y) y = α j *ᵥ Ω y + toward α y *ᵥ grad j Ω y := fun j => funext fun t => (toward_diff (hΩ.smooth y hy) t).2 j
  have e2 : ∀ j, α j *ᵥ grad j (fun y => toward α y *ᵥ Ω y) y = Ω y + (-(toward α y *ᵥ (α j *ᵥ grad j Ω y)) + (2 * (y j : ℂ)) • grad j Ω y) := fun j => by
    rw [e1, mulVec_add, mulVec_mulVec, Di.sqα, one_mulVec, mulVec_mulVec, swap_toward Di, add_mulVec, neg_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec]
  simp only [e2]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← mulVec_sum, hΩ.turns y hy]
  have e3 : ∑ j, (2 * (y j : ℂ)) • grad j Ω y = 0 := by
    simp only [mul_smul]
    rw [← Finset.smul_sum, hΩ.along y hy, smul_zero]
  rw [e3, add_zero, mulVec_smul, mulVec_mulVec, toward_sq Di, smul_mulVec, one_mulVec, smul_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← neg_smul, ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
  congr 1
  push_cast
  fsr

/-- The same with two functions of the distance. -/
theorem Spun.slope (Di : ElectronWave.IsDirac α β) {k : ℕ} {s : ℝ} {Ω : Coord 3 → Fin 4 → ℂ} (hΩ : Spun α β k s Ω) {y : Coord 3} (hy : y ≠ 0) {g h : ℝ → ℂ} {g₁ h₁ : ℂ} (hg : HasDerivAt g g₁ (radius y)) (hh : HasDerivAt h h₁ (radius y)) :
    (∀ t, DifferentiableAt ℝ (fun y => (g (radius y) • Ω y + h (radius y) • (toward α y *ᵥ Ω y)) t) y) ∧
    ∑ j, α j *ᵥ grad j (fun y => g (radius y) • Ω y + h (radius y) • (toward α y *ᵥ Ω y)) y = (h₁ * radius y + (k + 2) * h (radius y)) • Ω y + (g₁ / radius y - (k - 1) * g (radius y) / (radius y) ^ 2) • (toward α y *ᵥ Ω y) := by
  have rc : (radius y : ℂ) ≠ 0 := ofReal_ne_zero.2 (radius_ne hy)
  have hT : ∀ t, DifferentiableAt ℝ (fun y => (toward α y *ᵥ Ω y) t) y := fun t => (toward_diff (hΩ.smooth y hy) t).1
  have d1 : ∀ t, DifferentiableAt ℝ (fun y => g (radius y) * Ω y t) y := fun t => (pd_radial hy hg 0).1.fun_mul (hΩ.smooth y hy t)
  have d2 : ∀ t, DifferentiableAt ℝ (fun y => h (radius y) * (toward α y *ᵥ Ω y) t) y := fun t => (pd_radial hy hh 0).1.fun_mul (hT t)
  refine ⟨fun t => (d1 t).fun_add (d2 t), ?_⟩
  have e1 : ∀ j, grad j (fun y => g (radius y) • Ω y + h (radius y) • (toward α y *ᵥ Ω y)) y = grad j (fun y => g (radius y) • Ω y) y + grad j (fun y => h (radius y) • (toward α y *ᵥ Ω y)) y := fun j => funext fun t => by
    show pd j (fun y => g (radius y) * Ω y t + h (radius y) * (toward α y *ᵥ Ω y) t) y = _
    rw [coordPartial_add (d1 t) (d2 t)]; rfl
  have tow : ∀ v : Fin 4 → ℂ, ∑ j, ((y j / radius y : ℝ) : ℂ) • (α j *ᵥ v) = (radius y : ℂ)⁻¹ • (toward α y *ᵥ v) := fun v => by
    rw [toward, sum_mulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mulVec, smul_smul]; congr 1; push_cast; ring
  have a1 : ∑ j, α j *ᵥ grad j (fun y => g (radius y) • Ω y) y = (g₁ / radius y - (k - 1) * g (radius y) / (radius y) ^ 2) • (toward α y *ᵥ Ω y) := by
    have : ∀ j, α j *ᵥ grad j (fun y => g (radius y) • Ω y) y = g₁ • (((y j / radius y : ℝ) : ℂ) • (α j *ᵥ Ω y)) + g (radius y) • (α j *ᵥ grad j Ω y) := fun j => by
      rw [grad_radial hy hg (hΩ.smooth y hy), mulVec_add, mulVec_smul, mulVec_smul, smul_smul, mul_comm g₁]
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, tow, hΩ.turns y hy, smul_smul, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  have a2 : ∑ j, α j *ᵥ grad j (fun y => h (radius y) • (toward α y *ᵥ Ω y)) y = (h₁ * radius y + (k + 2) * h (radius y)) • Ω y := by
    have : ∀ j, α j *ᵥ grad j (fun y => h (radius y) • (toward α y *ᵥ Ω y)) y = h₁ • (((y j / radius y : ℝ) : ℂ) • (α j *ᵥ (toward α y *ᵥ Ω y))) + h (radius y) • (α j *ᵥ grad j (fun y => toward α y *ᵥ Ω y) y) := fun j => by
      rw [grad_radial (Ω := fun y => toward α y *ᵥ Ω y) hy hh hT, mulVec_add, mulVec_smul, mulVec_smul, smul_smul, mul_comm h₁]
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, tow, hΩ.turned Di hy, mulVec_mulVec, toward_sq Di, smul_mulVec, one_mulVec, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1; fsr
  simp only [e1, mulVec_add]
  rw [Finset.sum_add_distrib, a1, a2, add_comm]

/-- The turning function `((x + iy)/r)^n` of `Throat.round_every`, times a fixed spin. -/
def lobe (n : ℕ) (e : Fin 4 → ℂ) (y : Coord 3) : Fin 4 → ℂ := (((y 0 : ℂ) + I * (y 1 : ℂ)) ^ n * (((radius y) ^ n : ℝ) : ℂ)⁻¹) • e

theorem lobe_spun (n : ℕ) {s : ℝ} {e : Fin 4 → ℂ} (he : β *ᵥ e = (s : ℂ) • e) (up : α 0 *ᵥ e + I • (α 1 *ᵥ e) = 0) : Spun α β (n + 1) s (lobe n e) := by
  have R := round_every n
  set Y : Coord 3 → ℂ := fun y => ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ n * (((radius y) ^ n : ℝ) : ℂ)⁻¹ with hY
  have dY : ∀ y, y ≠ 0 → DifferentiableAt ℝ Y y := fun y hy => (R.smooth y hy).differentiableAt (by norm_num)
  have gr : ∀ y, y ≠ 0 → ∀ j, grad j (lobe n e) y = pd j Y y • e := fun y hy j => funext fun t => by
    show pd j (fun y => Y y * e t) y = _
    rw [pd_mul (dY y hy) (differentiableAt_const _), coordPartial_const, mul_zero, zero_add, Pi.smul_apply, smul_eq_mul, mul_comm]
  -- its slopes
  have sl : ∀ y, y ≠ 0 → ∃ c : ℂ, ∀ j, pd j Y y = c * (![1, I, 0] : Fin 3 → ℂ) j + ((-((n : ℝ) / radius y ^ 2) : ℝ) : ℂ) * Y y * (y j : ℂ) := fun y hy => by
    have r0 := radius_pos hy
    have rc : (radius y : ℂ) ≠ 0 := ofReal_ne_zero.2 r0.ne'
    have hz : ∀ j : Fin 3, DifferentiableAt ℝ (fun y : Coord 3 => ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ n) y ∧ pd j (fun y : Coord 3 => ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ n) y = n * ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ (n - 1) * (![1, I, 0] : Fin 3 → ℂ) j := fun j => by
      have h0 : HasFDerivAt (fun y : Coord 3 => (y 0 : ℂ) + I * (y 1 : ℂ)) (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) + I • ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) y :=
        (ofRealCLM.hasFDerivAt.comp y (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt).add ((ofRealCLM.hasFDerivAt.comp y (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt).const_mul I)
      have h1 := ((hasDerivAt_pow n ((y 0 : ℂ) + I * (y 1 : ℂ))).hasFDerivAt.restrictScalars ℝ).comp y h0
      have h1' : HasFDerivAt (fun y : Coord 3 => ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ n) _ y := h1
      refine ⟨h1'.differentiableAt, ?_⟩
      rw [coordPartial, h1'.fderiv]
      fin_cases j <;> simp [Pi.single_apply] <;> ring
    have hr : HasDerivAt (fun r : ℝ => (((r ^ n : ℝ)) : ℂ)⁻¹) (-(n : ℂ) * ((((radius y) ^ n : ℝ) : ℂ)⁻¹ * (radius y : ℂ)⁻¹)) (radius y) := by
      have h1 : HasDerivAt (fun r : ℝ => (((r ^ n : ℝ)) : ℂ)) (n * (radius y : ℂ) ^ (n - 1)) (radius y) := by
        have := ((hasDerivAt_pow n (radius y))).ofReal_comp
        push_cast at this; simpa using this
      refine (h1.inv (by exact_mod_cast pow_ne_zero n r0.ne')).congr_deriv ?_
      push_cast
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have e : (radius y : ℂ) ^ n = (radius y : ℂ) ^ (n - 1) * radius y := by rw [← pow_succ, Nat.sub_add_cancel h]
        have hq : (radius y : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ rc
        rw [e]; fsr
    refine ⟨n * ((y 0 : ℂ) + I * (y 1 : ℂ)) ^ (n - 1) * (((radius y) ^ n : ℝ) : ℂ)⁻¹, fun j => ?_⟩
    have h2 := pd_radial hy hr j
    rw [hY, pd_mul (hz j).1 h2.1, h2.2, (hz j).2]
    push_cast
    ring
  refine ⟨fun y hy t => (dY y hy).mul_const _, fun y hy => ?_, fun y => ?_, fun y hy => ?_⟩
  · simp only [gr y hy, smul_smul]
    rw [← Finset.sum_smul, R.along y hy, zero_smul]
  · rw [lobe, mulVec_smul, he, smul_comm]
  · obtain ⟨c, hc⟩ := sl y hy
    simp only [gr y hy, mulVec_smul, hc]
    have e1 : ∑ j, (c * (![1, I, 0] : Fin 3 → ℂ) j + ((-((n : ℝ) / radius y ^ 2) : ℝ) : ℂ) * Y y * (y j : ℂ)) • (α j *ᵥ e) = c • (α 0 *ᵥ e + I • (α 1 *ᵥ e)) + (((-((n : ℝ) / radius y ^ 2) : ℝ) : ℂ) * Y y) • (toward α y *ᵥ e) := by
      rw [toward, sum_mulVec, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [smul_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module
    rw [e1, up, smul_zero, zero_add]
    show _ = _ • (toward α y *ᵥ (Y y • e))
    rw [mulVec_smul, smul_smul]
    congr 2
    push_cast; ring

/-- **There is one for every `k` and both hands.** -/
theorem spun_up (n : ℕ) : Spun ElectronWave.alp ElectronWave.bet (n + 1) 1 (lobe n ![1, 0, 0, 0]) := by
  refine lobe_spun n ?_ ?_
  · funext i; fin_cases i <;> simp [ElectronWave.bet, mulVec, dotProduct, Fin.sum_univ_four]
  · funext i; fin_cases i <;> simp [ElectronWave.alp, ElectronWave.a0, ElectronWave.a1, mulVec, dotProduct, Fin.sum_univ_four]

theorem spun_down (n : ℕ) : Spun ElectronWave.alp ElectronWave.bet (n + 1) (-1) (lobe n ![0, 0, 1, 0]) := by
  refine lobe_spun n ?_ ?_
  · funext i; fin_cases i <;> simp [ElectronWave.bet, mulVec, dotProduct, Fin.sum_univ_four]
  · funext i; fin_cases i <;> simp [ElectronWave.alp, ElectronWave.a0, ElectronWave.a1, mulVec, dotProduct, Fin.sum_univ_four]

end turning

/-! ## 3. Dirac's equation at the edge of the hole -/

section edge
variable {α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ} {β : Matrix (Fin 4) (Fin 4) ℂ} {M q m w s : ℝ} {k : ℕ} {Ω : Coord 3 → Fin 4 → ℂ} {a b : ℝ → ℂ}

/-- **The electron's wave on space**: the two parts of `SpinWave.lean` at `x = M² w/r`. -/
def spinor (α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (M w : ℝ) (Ω : Coord 3 → Fin 4 → ℂ) (a b : ℝ → ℂ) (y : Coord 3) : Fin 4 → ℂ :=
  ((a (M ^ 2 * w / radius y) + b (M ^ 2 * w / radius y)) / radius y) • Ω y + ((b (M ^ 2 * w / radius y) - a (M ^ 2 * w / radius y)) / (radius y : ℂ) ^ 2) • (toward α y *ᵥ Ω y)

/-- `k` and the mass in one number. -/
def knot (k : ℕ) (s m M : ℝ) : ℂ := (k : ℂ) + I * ((s * (m * M) : ℝ) : ℂ)

theorem knot_norm (k : ℕ) {s : ℝ} (hs : s ^ 2 = 1) (m M : ℝ) : ‖knot k s m M‖ ^ 2 = k ^ 2 + (m * M) ^ 2 := by
  rw [← normSq_eq_norm_sq, knot, show (k : ℂ) + I * ((s * (m * M) : ℝ) : ℂ) = ((k : ℝ) : ℂ) + ((s * (m * M) : ℝ) : ℂ) * I by push_cast; ring, normSq_add_mul_I]
  linear_combination ((m * M) ^ 2) * hs

/-- **In the space at the edge of a charged hole, Dirac's equation is the wave of `SpinWave.lean`**, for a frequency `−w` below zero. -/
theorem hole_dirac (Di : ElectronWave.IsDirac α β) (hM : 0 < M) (hw : 0 < w) (hΩ : Spun α β k s Ω) (h : Two (q * M) (knot k s m M) a b) {p : Coord 4} (hp : space p ≠ 0) :
    Charged (rest (throat M)) (still (throat M)) (gam α β) (volt (throat M)) q m (worn (throat M) (-w) (spinor α M w Ω a b)) p := by
  set y := space p with hy
  have r0 := radius_pos hp
  have c0 : 0 < M ^ 2 * w := by positivity
  have x0 : 0 < M ^ 2 * w / radius y := div_pos c0 r0
  have rc : (radius y : ℂ) ≠ 0 := ofReal_ne_zero.2 r0.ne'
  have Mc : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  have wc : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  have hr1 : HasDerivAt (fun r : ℝ => M ^ 2 * w / r) (-(M ^ 2 * w) / radius y ^ 2) (radius y) := by
    have := ((hasDerivAt_id (radius y)).inv r0.ne').const_mul (M ^ 2 * w)
    refine (this.congr_deriv ?_)
    simp only [id]; ring
  have hid : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 (radius y) := (hasDerivAt_id _).ofReal_comp
  have da := (h.fall _ x0).scomp (radius y) hr1
  have db := (h.rise _ x0).scomp (radius y) hr1
  set A := a (M ^ 2 * w / radius y) with hA
  set B := b (M ^ 2 * w / radius y) with hB
  set A' := -I * ((1 - q * M / (M ^ 2 * w / radius y) : ℝ) : ℂ) * A - knot k s m M / ((M ^ 2 * w / radius y : ℝ) : ℂ) * B with hA'
  set B' := I * ((1 - q * M / (M ^ 2 * w / radius y) : ℝ) : ℂ) * B - star (knot k s m M) / ((M ^ 2 * w / radius y : ℝ) : ℂ) * A with hB'
  have dg : HasDerivAt (fun r : ℝ => (a (M ^ 2 * w / r) + b (M ^ 2 * w / r)) / (r : ℂ)) (((((-(M ^ 2 * w) / radius y ^ 2 : ℝ) : ℂ) * (A' + B')) * radius y - (A + B) * 1) / (radius y : ℂ) ^ 2) (radius y) := by
    refine ((da.add db).div hid rc).congr_deriv ?_
    rw [real_smul, real_smul, ← mul_add]; rfl
  have dh : HasDerivAt (fun r : ℝ => (b (M ^ 2 * w / r) - a (M ^ 2 * w / r)) / (r : ℂ) ^ 2) (((((-(M ^ 2 * w) / radius y ^ 2 : ℝ) : ℂ) * (B' - A')) * (radius y : ℂ) ^ 2 - (B - A) * (2 * radius y)) / ((radius y : ℂ) ^ 2) ^ 2) (radius y) := by
    have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) (2 * (radius y : ℂ)) (radius y) := by
      have h3 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) _ (radius y) := hid.pow 2
      refine h3.congr_deriv ?_
      push_cast; ring
    refine ((db.sub da).div h2 (pow_ne_zero 2 rc)).congr_deriv ?_
    rw [real_smul, real_smul, ← mul_sub]; rfl
  obtain ⟨sm, sl⟩ := hΩ.slope Di hp dg dh
  refine (dirac_rest_iff (V := throat M) (χ := spinor α M w Ω a b) Di (contDiffAt_pointMass hp (-M)) (throat_pos hM hp) sm).2 ?_
  rw [← hy, throat_eq]
  have e0 : spinor α M w Ω a b y = ((A + B) / radius y) • Ω y + ((B - A) / (radius y : ℂ) ^ 2) • (toward α y *ᵥ Ω y) := rfl
  have sl' : ∑ i, α i *ᵥ grad i (spinor α M w Ω a b) y = _ := sl
  rw [sl', e0, mulVec_add, mulVec_smul, mulVec_smul, hand_toward Di, hΩ.hand, mulVec_smul]
  have K : star (knot k s m M) = (k : ℂ) - I * ((s * (m * M) : ℝ) : ℂ) := by
    rw [knot, star_add, star_mul', star_def, conj_I, conj_ofReal, map_natCast]; ring
  -- the two coefficients
  have c1 : (((((-(M ^ 2 * w) / radius y ^ 2 : ℝ) : ℂ) * (B' - A')) * (radius y : ℂ) ^ 2 - (B - A) * (2 * radius y)) / ((radius y : ℂ) ^ 2) ^ 2) * radius y + (k + 2) * ((B - A) / (radius y : ℂ) ^ 2)
      = -I * (((M : ℂ) ^ 2 * w / (radius y : ℂ) ^ 3 - q * M / (radius y : ℂ) ^ 2 + s * (m * M) / (radius y : ℂ) ^ 2) * (A + B)) := by
    rw [hA', hB', K, knot]; push_cast
    field_simp
    ring
  have c2 : (((((-(M ^ 2 * w) / radius y ^ 2 : ℝ) : ℂ) * (A' + B')) * radius y - (A + B) * 1) / (radius y : ℂ) ^ 2) / radius y - (k - 1) * ((A + B) / radius y) / (radius y : ℂ) ^ 2
      = -I * (((M : ℂ) ^ 2 * w / (radius y : ℂ) ^ 4 - q * M / (radius y : ℂ) ^ 3 - s * (m * M) / (radius y : ℂ) ^ 3) * (B - A)) := by
    rw [hA', hB', K, knot]; push_cast
    field_simp
    ring
  have ii : ∀ v z : ℂ, -(I * v) * (-I * z) = -(v * z) := fun v z => by linear_combination (v * z) * I_sq
  rw [c1, c2]
  have f1 : ((M / radius y * (-w + q * (M / radius y)⁻¹) : ℝ) : ℂ) * ((A + B) / radius y) = -(I * ((M / radius y : ℝ) : ℂ)⁻¹) * (-I * (((M : ℂ) ^ 2 * w / (radius y : ℂ) ^ 3 - q * M / (radius y : ℂ) ^ 2 + s * (m * M) / (radius y : ℂ) ^ 2) * (A + B))) + m * ((A + B) / radius y * s) := by
    rw [ii]; push_cast; field_simp; ring
  have f2 : ((M / radius y * (-w + q * (M / radius y)⁻¹) : ℝ) : ℂ) * ((B - A) / (radius y : ℂ) ^ 2) = -(I * ((M / radius y : ℝ) : ℂ)⁻¹) * (-I * (((M : ℂ) ^ 2 * w / (radius y : ℂ) ^ 4 - q * M / (radius y : ℂ) ^ 3 - s * (m * M) / (radius y : ℂ) ^ 3) * (B - A))) - m * ((B - A) / (radius y : ℂ) ^ 2 * s) := by
    rw [ii]; push_cast; field_simp; ring
  generalize ((M / radius y * (-w + q * (M / radius y)⁻¹) : ℝ) : ℂ) = E at *
  generalize (A + B) / (radius y : ℂ) = g at *
  generalize (B - A) / (radius y : ℂ) ^ 2 = z at *
  generalize -I * (((M : ℂ) ^ 2 * w / (radius y : ℂ) ^ 3 - q * M / (radius y : ℂ) ^ 2 + s * (m * M) / (radius y : ℂ) ^ 2) * (A + B)) = Z1 at *
  generalize -I * (((M : ℂ) ^ 2 * w / (radius y : ℂ) ^ 4 - q * M / (radius y : ℂ) ^ 3 - s * (m * M) / (radius y : ℂ) ^ 3) * (B - A)) = Z2 at *
  generalize -(I * ((M / radius y : ℝ) : ℂ)⁻¹) = v at *
  generalize Ω y = X at *
  generalize toward α y *ᵥ X = Y at *
  have l1 : E • (g • X + z • Y) = (E * g) • X + (E * z) • Y := by module
  rw [l1, f1, f2]
  module

/-- The size of the wave's number `u`, for a charge, a mass, a hole and a `k`. -/
def sizeE (q m M : ℝ) (k : ℕ) : ℝ := √((q * M) ^ 2 - (m * M) ^ 2 - (k : ℝ) ^ 2)

theorem sizeE_mem {q m M : ℝ} {k : ℕ} (hq : 0 ≤ q * M) (hk : 0 < k) (big : (m * M) ^ 2 + (k : ℝ) ^ 2 < (q * M) ^ 2) {s : ℝ} (hs : s ^ 2 = 1) : 0 < sizeE q m M k ∧ sizeE q m M k < q * M ∧ ‖knot k s m M‖ ^ 2 = (q * M) ^ 2 - sizeE q m M k ^ 2 := by
  have pos : 0 < (q * M) ^ 2 - (m * M) ^ 2 - (k : ℝ) ^ 2 := by linarith
  have hs2 : sizeE q m M k ^ 2 = (q * M) ^ 2 - (m * M) ^ 2 - (k : ℝ) ^ 2 := Real.sq_sqrt pos.le
  have k0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine ⟨Real.sqrt_pos.2 pos, ?_, by rw [knot_norm k hs, hs2]; ring⟩
  refine lt_of_pow_lt_pow_left₀ 2 hq ?_
  rw [hs2]
  have := sq_nonneg (m * M)
  have := pow_pos k0 2
  linarith

/-- **A charged hole makes electrons.** When the charge is large enough, of every wave of the electron below zero energy that only falls in at the edge, `1 − N` comes back from the far end, `N = numberE (qM) (sizeE q m M k)`, between nothing and one. -/
theorem hole_makes_electrons (Di : ElectronWave.IsDirac α β) (hM : 0 < M) (hw : 0 < w) (hq : 0 ≤ q) (hk : 0 < k) (hs : s ^ 2 = 1) (hΩ : Spun α β k s Ω) (big : (m * M) ^ 2 + (k : ℝ) ^ 2 < (q * M) ^ 2) (h : Two (q * M) (knot k s m M) a b) (falls : Tendsto b atTop (𝓝 0)) (some : ∃ x, 0 < x ∧ (a x ≠ 0 ∨ b x ≠ 0)) :
    (∀ p : Coord 4, space p ≠ 0 → Charged (rest (throat M)) (still (throat M)) (gam α β) (volt (throat M)) q m (worn (throat M) (-w) (spinor α M w Ω a b)) p) ∧
      (0 < numberE (q * M) (sizeE q m M k) ∧ numberE (q * M) (sizeE q m M k) < 1) ∧
      ∃ sent : ℝ, 0 < sent ∧ Tendsto (goes (q * M) (sizeE q m M k) (knot k s m M) (sizeE q m M k) a b) (𝓝[>] 0) (𝓝 sent) ∧
        Tendsto (goes (q * M) (sizeE q m M k) (knot k s m M) (-sizeE q m M k) a b) (𝓝[>] 0) (𝓝 ((1 - numberE (q * M) (sizeE q m M k)) * sent)) := by
  obtain ⟨u0, u1, hn⟩ := sizeE_mem (mul_nonneg hq hM.le) hk big hs
  exact ⟨fun p hp => hole_dirac Di hM hw hΩ h hp, numberE_mem u0 u1, comes_back_less u0 u1 hn h falls some⟩

end edge

/-! ## 4. It counts pairs -/

/-- One less of the kind `0`: what is sent from far away. The four states are: none, one of the kind `1`, one of the kind `0`, both. -/
def f0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

/-- One less of the kind `1`: what comes out of the edge, with the other charge. -/
def f1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]

/-- The mean in the state with none of either. -/
def mean (T : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := T 0 0

/-- **The electron's exchange rules.** -/
theorem rules : f0 * f0ᴴ + f0ᴴ * f0 = 1 ∧ f1 * f1ᴴ + f1ᴴ * f1 = 1 ∧ f0 * f1 + f1 * f0 = 0 ∧ f0ᴴ * f1ᴴ + f1ᴴ * f0ᴴ = 0 := by
  have c0 : f0ᴴ = !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [f0, Matrix.conjTranspose_apply]
  have c1 : f1ᴴ = !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [f1, Matrix.conjTranspose_apply]
  rw [c0, c1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [f0, f1, Matrix.mul_apply, Fin.sum_univ_four]

/-- A mixture of the two. -/
def mix (A B : ℂ) : Matrix (Fin 4) (Fin 4) ℂ := A • f0 + B • f1ᴴ

/-- **A mixture is an electron itself exactly if `|A|² + |B|² = 1`.** -/
theorem mix_rule (A B : ℂ) : mix A B * (mix A B)ᴴ + (mix A B)ᴴ * mix A B = ((‖A‖ ^ 2 + ‖B‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  obtain ⟨r0, r1, r2, r3⟩ := rules
  have c : (mix A B)ᴴ = star A • f0ᴴ + star B • f1 := by rw [mix, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_conjTranspose]
  have e : mix A B * (mix A B)ᴴ + (mix A B)ᴴ * mix A B = (A * star A) • (f0 * f0ᴴ + f0ᴴ * f0) + (B * star B) • (f1 * f1ᴴ + f1ᴴ * f1) + (A * star B) • (f0 * f1 + f1 * f0) + (B * star A) • (f0ᴴ * f1ᴴ + f1ᴴ * f0ᴴ) := by
    rw [c, mix]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    module
  have n : ((‖A‖ ^ 2 + ‖B‖ ^ 2 : ℝ) : ℂ) = A * star A + B * star B := by rw [star_def, mul_conj', mul_conj']; push_cast; rfl
  rw [e, r0, r1, r2, r3, smul_zero, smul_zero, add_zero, add_zero, ← add_smul, n]

/-- **How many there are when nothing is sent**: `|B|²`. -/
theorem mix_mean (A B : ℂ) : mean ((mix A B)ᴴ * mix A B) = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
  have n : ((‖B‖ ^ 2 : ℝ) : ℂ) = star B * B := (OneLaw.star_self B).symm
  rw [n, mean]
  simp [mix, f0, f1, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]

section count
variable {L u : ℝ} {ν : ℂ} {a b : ℝ → ℂ}

/-- How much of the far wave is in it, with the weight of one quantum. -/
def part (L u : ℝ) (ν : ℂ) (v : ℝ) (a b : ℝ → ℂ) (x : ℝ) : ℂ := (((√(2 * u * (L + v)))⁻¹ : ℝ) : ℂ) * (I * ((L + v : ℝ) : ℂ) * a x - ν * b x)

theorem part_size {v : ℝ} (h : 0 ≤ 2 * u * (L + v)) (x : ℝ) : ‖part L u ν v a b x‖ ^ 2 = goes L u ν v a b x := by
  rw [part, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h, goes, div_eq_inv_mul]

/-- How much of the far wave is in the electron's field of one frequency: the falling wave times `P`, and the wave that comes out of the edge (`Two.mirror`) times `R`. -/
def field (L u : ℝ) (ν : ℂ) (v : ℝ) (a b : ℝ → ℂ) (P R : Matrix (Fin 4) (Fin 4) ℂ) (x : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := part L u ν v a b x • P + part L u ν v (fun x => star (b x)) (fun x => star (a x)) x • R

/-- **What returns is fixed by what is sent.** Let what is sent at the distance `x` be the electron `f0`, and what comes out of the edge a multiple of `f1ᴴ`, the other charge made. Then what returns is a mixture. If it is an electron itself, then with nothing sent there are as many as are missing of one that is sent. -/
theorem forced (hu : 0 < u) (huL : u < L) {x : ℝ} (some : 0 < goes L u ν u a b x) {P : Matrix (Fin 4) (Fin 4) ℂ} {r : ℂ} (one : field L u ν u a b P (r • f1ᴴ) x = f0) :
    ∃ A B : ℂ, field L u ν (-u) a b P (r • f1ᴴ) x = mix A B ∧ ‖A‖ ^ 2 = goes L u ν (-u) a b x / goes L u ν u a b x ∧
      (mix A B * (mix A B)ᴴ + (mix A B)ᴴ * mix A B = 1 → mean ((mix A B)ᴴ * mix A B) = ((1 - goes L u ν (-u) a b x / goes L u ν u a b x : ℝ) : ℂ)) := by
  have g1 : 0 ≤ 2 * u * (L + u) := by nlinarith
  have g2 : 0 ≤ 2 * u * (L + -u) := mul_nonneg (by linarith) (by linarith)
  have n1 := part_size (ν := ν) (a := a) (b := b) g1 x
  have n2 := part_size (ν := ν) (a := a) (b := b) g2 x
  rw [field] at one
  rw [field]
  generalize part L u ν u a b x = S at *
  generalize part L u ν (-u) a b x = T at *
  generalize part L u ν u (fun x => star (b x)) (fun x => star (a x)) x = S' at *
  generalize part L u ν (-u) (fun x => star (b x)) (fun x => star (a x)) x = T' at *
  have S0 : S ≠ 0 := fun h => by rw [h, norm_zero] at n1; rw [← n1] at some; norm_num at some
  have hA : ‖T / S‖ ^ 2 = goes L u ν (-u) a b x / goes L u ν u a b x := by rw [norm_div, div_pow, n1, n2]
  refine ⟨T / S, r * (T' - T / S * S'), ?_, hA, fun h => ?_⟩
  · have hP : P = S⁻¹ • (f0 - (S' * r) • f1ᴴ) := by
      rw [← one, smul_smul, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ S0, one_smul]
    rw [hP, mix, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, div_eq_mul_inv]
    module
  · rw [mix_rule] at h
    have h1 := congrFun (congrFun h 0) 0
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h1
    have h2 : ‖T / S‖ ^ 2 + ‖r * (T' - T / S * S')‖ ^ 2 = 1 := by exact_mod_cast h1
    rw [mix_mean, ← hA]
    congr 1; linarith

/-- **There is such a field**, at every distance where something falls in. -/
theorem field_exists (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) {x : ℝ} (fall : 0 < ‖a x‖ ^ 2 - ‖b x‖ ^ 2) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (r A B : ℂ), field L u ν u a b P (r • f1ᴴ) x = f0 ∧ field L u ν (-u) a b P (r • f1ᴴ) x = mix A B ∧ mix A B * (mix A B)ᴴ + (mix A B)ᴴ * mix A B = 1 := by
  have g1 : 0 ≤ 2 * u * (L + u) := by nlinarith
  have g2 : 0 ≤ 2 * u * (L + -u) := mul_nonneg (by linarith) (by linarith)
  have n1 := part_size (ν := ν) (a := a) (b := b) g1 x
  have n2 := part_size (ν := ν) (a := a) (b := b) g2 x
  have n3 := part_size (ν := ν) (a := fun x => star (b x)) (b := fun x => star (a x)) g1 x
  have n4 := part_size (ν := ν) (a := fun x => star (b x)) (b := fun x => star (a x)) g2 x
  have s1 := two_split (a := a) (b := b) hu huL hν x
  have s2 := two_split (a := fun x => star (b x)) (b := fun x => star (a x)) hu huL hν x
  simp only [norm_star] at s2
  rw [← n1, ← n2] at s1
  rw [← n3, ← n4] at s2
  simp only [field]
  generalize part L u ν u a b x = S at *
  generalize part L u ν (-u) a b x = T at *
  generalize part L u ν u (fun x => star (b x)) (fun x => star (a x)) x = S' at *
  generalize part L u ν (-u) (fun x => star (b x)) (fun x => star (a x)) x = T' at *
  set F := ‖a x‖ ^ 2 - ‖b x‖ ^ 2 with hF
  have t0 := sq_nonneg ‖T‖
  have t1 := sq_nonneg ‖S'‖
  have S2 : 0 < ‖S‖ ^ 2 := by linarith
  have S0 : S ≠ 0 := fun h => by rw [h, norm_zero] at S2; norm_num at S2
  have d0 : T' - T / S * S' ≠ 0 := fun h => by
    have h1 : T' * S = T * S' := by
      have := sub_eq_zero.1 h
      rw [this]; field_simp
    have h2 := congrArg (fun z => ‖z‖ ^ 2) h1
    simp only [norm_mul, mul_pow] at h2
    have e1 : ‖T'‖ ^ 2 = ‖S'‖ ^ 2 + F := by linarith
    have e2 : ‖S‖ ^ 2 = ‖T‖ ^ 2 + F := by linarith
    rw [e1, e2] at h2
    nlinarith
  have lt : 0 ≤ 1 - ‖T / S‖ ^ 2 := by
    rw [norm_div, div_pow, sub_nonneg, div_le_one S2]; linarith
  refine ⟨S⁻¹ • (f0 - (S' * (((√(1 - ‖T / S‖ ^ 2) : ℝ) : ℂ) / (T' - T / S * S'))) • f1ᴴ), ((√(1 - ‖T / S‖ ^ 2) : ℝ) : ℂ) / (T' - T / S * S'), T / S, ((√(1 - ‖T / S‖ ^ 2) : ℝ) : ℂ), ?_, ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ S0, one_smul, smul_smul, sub_add_cancel]
  · generalize ((√(1 - ‖T / S‖ ^ 2) : ℝ) : ℂ) = z
    have e : z = z / (T' - T / S * S') * (T' - T / S * S') := (div_mul_cancel₀ _ d0).symm
    rw [mix]
    nth_rewrite 3 [e]
    generalize z / (T' - T / S * S') = r
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, div_eq_mul_inv]
    module
  · rw [mix_rule, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt lt, add_sub_cancel, ofReal_one, one_smul]

/-- **Near the far end what is missing is the number of pairs**, for every wave that only falls in at the edge. -/
theorem electrons_from_nothing (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) (h : Two L ν a b) (falls : Tendsto b atTop (𝓝 0)) (some : ∃ x, 0 < x ∧ (a x ≠ 0 ∨ b x ≠ 0)) :
    Tendsto (fun x => 1 - goes L u ν (-u) a b x / goes L u ν u a b x) (𝓝[>] 0) (𝓝 (numberE L u)) ∧ ∀ x, 0 < x → 0 < ‖a x‖ ^ 2 - ‖b x‖ ^ 2 := by
  obtain ⟨S, S0, t1, t2⟩ := comes_back_less hu huL hν h falls some
  refine ⟨?_, fun x hx => (falls_far hu huL hν h falls hx).2.2 some⟩
  have h1 := (t2.div t1 S0.ne').const_sub 1
  rwa [mul_div_cancel_right₀ _ S0.ne', sub_sub_cancel] at h1

end count

/-! ## 5. The border, large holes, and how often -/

/-- **Only a particle with more charge than mass is made.** -/
theorem border {e m M : ℝ} (he : 0 ≤ e) {k : ℕ} (hk : 0 < k) (big : (m * M) ^ 2 + (k : ℝ) ^ 2 < (e * m * M) ^ 2) : 1 < e := by
  by_contra hc
  push Not at hc
  have h1 : (e * m * M) ^ 2 ≤ (m * M) ^ 2 := by
    rw [show (e * m * M) ^ 2 = e ^ 2 * (m * M) ^ 2 by ring]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ he hc)
  have h2 : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 hk) 2
  linarith

/-- **And by every hole that is large enough.** -/
theorem large_hole {e m : ℝ} (he : 1 < e) (hm : 0 < m) (k : ℕ) : ∀ᶠ M : ℝ in atTop, (m * M) ^ 2 + (k : ℝ) ^ 2 < (e * m * M) ^ 2 := by
  have h : 0 < (e ^ 2 - 1) * m ^ 2 := mul_pos (by nlinarith) (by positivity)
  have h1 : Tendsto (fun M : ℝ => (e ^ 2 - 1) * m ^ 2 * M ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).const_mul_atTop h
  filter_upwards [h1.eventually (eventually_gt_atTop ((k : ℝ) ^ 2))] with M hM
  nlinarith

/-- The number with spin and without. -/
theorem number_both (L u : ℝ) : numberE L u = (Real.exp (-(2 * (Real.pi * (L - u)))) - Real.exp (-(2 * (Real.pi * (L + u))))) / (1 - Real.exp (-(2 * (Real.pi * (L + u))))) := by
  have m1 : Real.exp (-(2 * (Real.pi * (L - u)))) = Real.exp (-(2 * (Real.pi * L))) * Real.exp (2 * (Real.pi * u)) := by rw [← Real.exp_add]; congr 1; ring
  have m2 : Real.exp (-(2 * (Real.pi * (L + u)))) = Real.exp (-(2 * (Real.pi * L))) * Real.exp (-(2 * (Real.pi * u))) := by rw [← Real.exp_add]; congr 1; ring
  have m3 : Real.exp (-(2 * (Real.pi * L))) * Real.exp (2 * (Real.pi * L)) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have m4 := Real.exp_pos (-(2 * (Real.pi * L)))
  rw [numberE, m1, m2, show (1 : ℝ) - Real.exp (-(2 * (Real.pi * L))) * Real.exp (-(2 * (Real.pi * u))) = Real.exp (-(2 * (Real.pi * L))) * (Real.exp (2 * (Real.pi * L)) - Real.exp (-(2 * (Real.pi * u)))) by linear_combination -m3, ← mul_sub, mul_div_mul_left _ _ m4.ne']

/-- **For a large hole it is the electron's chance in a uniform field**: with the force `ε = q/M` at the edge, the mass `m` and the momentum `p` across. -/
theorem flat_limit {ε : ℝ} (hε : 0 < ε) (m p : ℝ) : Tendsto (fun M : ℝ => numberE (ε * M ^ 2) √((ε * M ^ 2) ^ 2 - (m ^ 2 + p ^ 2) * M ^ 2)) atTop (𝓝 (HowOften.share m ε p 0)) := by
  have h := Throat.flat_limit hε m p
  set y : ℝ → ℝ := fun M => Real.exp (-(2 * (Real.pi * (ε * M ^ 2 + √((ε * M ^ 2) ^ 2 - (m ^ 2 + p ^ 2) * M ^ 2))))) with hy
  have y0 : Tendsto y atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => 2 * (Real.pi * (ε * M ^ 2))) atTop atTop := (((tendsto_pow_atTop two_ne_zero).const_mul_atTop hε).const_mul_atTop Real.pi_pos).const_mul_atTop two_pos
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    refine squeeze_zero (fun M => (Real.exp_pos _).le) (fun M => Real.exp_le_exp.2 ?_) h2
    have := Real.sqrt_nonneg ((ε * M ^ 2) ^ 2 - (m ^ 2 + p ^ 2) * M ^ 2)
    have := Real.pi_pos
    nlinarith
  have h1 := (h.mul (y0.const_add 1)).div (y0.const_sub 1) (by norm_num)
  rw [add_zero, sub_zero, mul_one, div_one] at h1
  refine h1.congr fun M => ?_
  rw [number_both]
  show number (ε * M ^ 2) √((ε * M ^ 2) ^ 2 - (m ^ 2 + p ^ 2) * M ^ 2) * (1 + y M) / (1 - y M) = _
  have p1 : 1 + y M ≠ 0 := (add_pos one_pos (Real.exp_pos _)).ne'
  rw [number, div_mul_cancel₀ _ p1]

/-- All the ways to turn: `2k` ways to lie and two hands for each `k`, as far as the charge allows. -/
def allSpins (q m M : ℝ) : ℝ := ∑ k ∈ (Finset.range ⌈q * M⌉₊).filter fun k : ℕ => 0 < k ∧ (m * M) ^ 2 + (k : ℝ) ^ 2 < (q * M) ^ 2, 4 * (k : ℝ) * numberE (q * M) (sizeE q m M k)

/-- None is left out. -/
theorem none_left {q m M : ℝ} (hq : 0 ≤ q * M) {k : ℕ} (hk : 0 < k) (big : (m * M) ^ 2 + (k : ℝ) ^ 2 < (q * M) ^ 2) : k ∈ (Finset.range ⌈q * M⌉₊).filter fun k : ℕ => 0 < k ∧ (m * M) ^ 2 + (k : ℝ) ^ 2 < (q * M) ^ 2 := by
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 ?_), hk, big⟩
  have h1 : (k : ℝ) ^ 2 < (q * M) ^ 2 := by have := sq_nonneg (m * M); linarith
  exact lt_of_pow_lt_pow_left₀ 2 hq h1

/-- The pairs made within `r₀` in the time `T`: the waves are `2π/T` apart, and those with `w < q r₀/M` make theirs there (`Throat.made_at`). -/
def madeThere (q m M r₀ T : ℝ) : ℝ := ⌈q * r₀ / M / (2 * Real.pi) * T⌉₊ * allSpins q m M

/-- **How often, for electrons at a charged hole**: for each time, `q r₀/(2πM) · Σ 4k · numberE` from within `r₀`. -/
theorem rate_there {q M r₀ : ℝ} (m : ℝ) (hq : 0 < q) (hM : 0 < M) (hr : 0 < r₀) : Tendsto (fun T => madeThere q m M r₀ T / T) atTop (𝓝 (q * r₀ / (2 * Real.pi * M) * allSpins q m M)) := by
  have := Real.pi_pos
  have h1 : Tendsto (fun T : ℝ => (⌈q * r₀ / M / (2 * Real.pi) * T⌉₊ : ℝ) / T) atTop (𝓝 (q * r₀ / M / (2 * Real.pi))) := tendsto_nat_ceil_mul_div_atTop (by positivity)
  have h2 := h1.mul_const (allSpins q m M)
  rw [show q * r₀ / M / (2 * Real.pi) = q * r₀ / (2 * Real.pi * M) by fsr] at h2
  refine h2.congr fun T => ?_
  rw [madeThere, show q * r₀ / M / (2 * Real.pi) = q * r₀ / (2 * Real.pi * M) by fsr]; ring

end RH.ShrinkingPair.ElectronHole

end

#print axioms RH.ShrinkingPair.ElectronHole.Spun.turned
#print axioms RH.ShrinkingPair.ElectronHole.Spun.slope
#print axioms RH.ShrinkingPair.ElectronHole.spun_up
#print axioms RH.ShrinkingPair.ElectronHole.spun_down
#print axioms RH.ShrinkingPair.ElectronHole.hole_dirac
#print axioms RH.ShrinkingPair.ElectronHole.hole_makes_electrons
#print axioms RH.ShrinkingPair.ElectronHole.mix_rule
#print axioms RH.ShrinkingPair.ElectronHole.mix_mean
#print axioms RH.ShrinkingPair.ElectronHole.forced
#print axioms RH.ShrinkingPair.ElectronHole.field_exists
#print axioms RH.ShrinkingPair.ElectronHole.electrons_from_nothing
#print axioms RH.ShrinkingPair.ElectronHole.border
#print axioms RH.ShrinkingPair.ElectronHole.large_hole
#print axioms RH.ShrinkingPair.ElectronHole.flat_limit
#print axioms RH.ShrinkingPair.ElectronHole.rate_there
