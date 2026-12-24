import Vendor.Whole.Dec24.GravityLaw.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

/-!
# The null derivatives on the `(τ, θ)` plane

`Dp = ∂_τ + e^(−τ) ∂_θ` and `Dm = ∂_τ − e^(−τ) ∂_θ`: their product rules, their commutator
`Dm Dp F = Dp Dm F − (Dp F − Dm F)`, and `Dm F`, `Dp F` as derivatives along the null curves `θ = k ± e^(−τ)`.
`NullSys`: the first-order system satisfied by the null velocities of a Gowdy solution in the orthonormal frame of the
half-plane, and its reflection `θ ↦ −θ`.

On the proof path: the decoupling of the points is proved along these curves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology
open Filter

/-- The point `(τ, θ)`. -/
def pt (t x : ℝ) : Coord 2 := ![t, x]

@[simp] theorem pt_zero (t x : ℝ) : pt t x 0 = t := rfl
@[simp] theorem pt_one (t x : ℝ) : pt t x 1 = x := rfl
theorem pt_eta (r : Coord 2) : pt (r 0) (r 1) = r := by ext i; fin_cases i <;> rfl

/-- `∂_τ + e^(−τ) ∂_θ`. -/
def Dp (F : Coord 2 → ℝ) (r : Coord 2) : ℝ := coordPartial 0 F r + Real.exp (-r 0) * coordPartial 1 F r

/-- `∂_τ − e^(−τ) ∂_θ`. -/
def Dm (F : Coord 2 → ℝ) (r : Coord 2) : ℝ := coordPartial 0 F r - Real.exp (-r 0) * coordPartial 1 F r

section Rules

variable {F G : Coord 2 → ℝ} {r : Coord 2}

theorem Dp_congr (h : F =ᶠ[𝓝 r] G) : Dp F r = Dp G r := by simp only [Dp, coordPartial_congr h]
theorem Dm_congr (h : F =ᶠ[𝓝 r] G) : Dm F r = Dm G r := by simp only [Dm, coordPartial_congr h]

theorem Dp_add (hF : DifferentiableAt ℝ F r) (hG : DifferentiableAt ℝ G r) :
    Dp (fun q => F q + G q) r = Dp F r + Dp G r := by simp only [Dp, coordPartial_add hF hG]; ring
theorem Dm_add (hF : DifferentiableAt ℝ F r) (hG : DifferentiableAt ℝ G r) :
    Dm (fun q => F q + G q) r = Dm F r + Dm G r := by simp only [Dm, coordPartial_add hF hG]; ring
theorem Dp_sub (hF : DifferentiableAt ℝ F r) (hG : DifferentiableAt ℝ G r) :
    Dp (fun q => F q - G q) r = Dp F r - Dp G r := by simp only [Dp, coordPartial_sub hF hG]; ring
theorem Dm_sub (hF : DifferentiableAt ℝ F r) (hG : DifferentiableAt ℝ G r) :
    Dm (fun q => F q - G q) r = Dm F r - Dm G r := by simp only [Dm, coordPartial_sub hF hG]; ring
theorem Dp_mul (hF : DifferentiableAt ℝ F r) (hG : DifferentiableAt ℝ G r) :
    Dp (fun q => F q * G q) r = Dp F r * G r + F r * Dp G r := by simp only [Dp, coordPartial_mul hF hG]; ring
theorem Dm_mul (hF : DifferentiableAt ℝ F r) (hG : DifferentiableAt ℝ G r) :
    Dm (fun q => F q * G q) r = Dm F r * G r + F r * Dm G r := by simp only [Dm, coordPartial_mul hF hG]; ring
theorem Dp_half : Dp (fun q => F q / 2) r = Dp F r / 2 := by simp only [Dp, coordPartial_div_const]; ring
theorem Dm_half : Dm (fun q => F q / 2) r = Dm F r / 2 := by simp only [Dm, coordPartial_div_const]; ring
theorem Dp_neg : Dp (fun q => -F q) r = -Dp F r := by simp only [Dp, coordPartial_neg]; ring
theorem Dp_exp (hF : DifferentiableAt ℝ F r) : Dp (fun q => Real.exp (F q)) r = Real.exp (F r) * Dp F r := by
  simp only [Dp, coordPartial_exp hF]; ring
theorem Dm_exp (hF : DifferentiableAt ℝ F r) : Dm (fun q => Real.exp (F q)) r = Real.exp (F r) * Dm F r := by
  simp only [Dm, coordPartial_exp hF]; ring

theorem coordPartial_one_eq : coordPartial 1 F r = Real.exp (r 0) * ((Dp F r - Dm F r) / 2) := by
  have h : Real.exp (r 0) * Real.exp (-r 0) = 1 := by rw [← Real.exp_add]; simp
  simp only [Dp, Dm]; linear_combination (-coordPartial 1 F r) * h

theorem coordPartial_zero_eq : coordPartial 0 F r = (Dp F r + Dm F r) / 2 := by simp only [Dp, Dm]; ring

theorem contDiffAt_exp_neg {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun q : Coord 2 => Real.exp (-q 0)) r :=
  ((contDiffAt_apply ℝ ℝ 0 r).neg).exp

theorem contDiffAt_Dp {m k : WithTop ℕ∞} (hF : ContDiffAt ℝ k F r) (h : m + 1 ≤ k) : ContDiffAt ℝ m (Dp F) r :=
  (contDiffAt_coordPartial hF h 0).add (contDiffAt_exp_neg.mul (contDiffAt_coordPartial hF h 1))

theorem contDiffAt_Dm {m k : WithTop ℕ∞} (hF : ContDiffAt ℝ k F r) (h : m + 1 ≤ k) : ContDiffAt ℝ m (Dm F) r :=
  (contDiffAt_coordPartial hF h 0).sub (contDiffAt_exp_neg.mul (contDiffAt_coordPartial hF h 1))

theorem coordPartial_exp_neg (i : Fin 2) :
    coordPartial i (fun q : Coord 2 => Real.exp (-q 0)) r = if i = 0 then -Real.exp (-r 0) else 0 := by
  rw [coordPartial_coord_fun (fun t => Real.exp (-t)) i 0 r]
  have h : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-r 0)) (r 0) := by
    simpa using (hasDerivAt_neg (r 0)).exp
  rw [h.deriv]

/-- `Dm Dp F = F_ττ − e^(−2τ) F_θθ − e^(−τ) F_θ`. -/
theorem Dm_Dp (hF : ContDiffAt ℝ 2 F r) :
    Dm (Dp F) r = coordPartial 0 (coordPartial 0 F) r -
      Real.exp (-r 0) ^ 2 * coordPartial 1 (coordPartial 1 F) r - Real.exp (-r 0) * coordPartial 1 F r := by
  have h0 := differentiableAt_coordPartial hF 0
  have h1 := differentiableAt_coordPartial hF 1
  have he : DifferentiableAt ℝ (fun q : Coord 2 => Real.exp (-q 0)) r :=
    (contDiffAt_exp_neg (m := 1)).differentiableAt (by norm_num)
  have key : ∀ i, coordPartial i (Dp F) r = coordPartial i (coordPartial 0 F) r +
      ((if i = 0 then -Real.exp (-r 0) else 0) * coordPartial 1 F r +
        Real.exp (-r 0) * coordPartial i (coordPartial 1 F) r) := fun i => by
    unfold Dp
    rw [coordPartial_add h0 (he.fun_mul h1), coordPartial_mul he h1, coordPartial_exp_neg]
  simp only [Dm, key, coordPartial_comm hF 1 0]
  simp
  ring

/-- `Dp Dm F = F_ττ − e^(−2τ) F_θθ + e^(−τ) F_θ`. -/
theorem Dp_Dm (hF : ContDiffAt ℝ 2 F r) :
    Dp (Dm F) r = coordPartial 0 (coordPartial 0 F) r -
      Real.exp (-r 0) ^ 2 * coordPartial 1 (coordPartial 1 F) r + Real.exp (-r 0) * coordPartial 1 F r := by
  have h0 := differentiableAt_coordPartial hF 0
  have h1 := differentiableAt_coordPartial hF 1
  have he : DifferentiableAt ℝ (fun q : Coord 2 => Real.exp (-q 0)) r :=
    (contDiffAt_exp_neg (m := 1)).differentiableAt (by norm_num)
  have key : ∀ i, coordPartial i (Dm F) r = coordPartial i (coordPartial 0 F) r -
      ((if i = 0 then -Real.exp (-r 0) else 0) * coordPartial 1 F r +
        Real.exp (-r 0) * coordPartial i (coordPartial 1 F) r) := fun i => by
    unfold Dm
    rw [coordPartial_sub h0 (he.fun_mul h1), coordPartial_mul he h1, coordPartial_exp_neg]
  simp only [Dp, key, coordPartial_comm hF 1 0]
  simp
  ring

/-- The commutator of the null derivatives. -/
theorem Dm_Dp_comm (hF : ContDiffAt ℝ 2 F r) : Dm (Dp F) r = Dp (Dm F) r - (Dp F r - Dm F r) := by
  rw [Dm_Dp hF, Dp_Dm hF]; simp only [Dp, Dm]; ring

end Rules

/-! ## Derivatives along curves -/

theorem hasDerivAt_curve {F : Coord 2 → ℝ} {x : ℝ → ℝ} {x' t : ℝ} (hF : DifferentiableAt ℝ F (pt t (x t)))
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => F (pt s (x s))) (coordPartial 0 F (pt t (x t)) + x' * coordPartial 1 F (pt t (x t))) t := by
  have h1 : HasDerivAt (fun s => pt s (x s)) (pt 1 x') t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_id' t
    · exact hx
  have h2 := hF.hasFDerivAt.comp_hasDerivAt t h1
  have e : pt 1 x' = Pi.single 0 1 + x' • Pi.single 1 1 := by ext i; fin_cases i <;> simp [pt]
  refine h2.congr_deriv ?_
  rw [e, map_add, map_smul]; rfl

theorem hasDerivAt_theta {F : Coord 2 → ℝ} {t x : ℝ} (hF : DifferentiableAt ℝ F (pt t x)) :
    HasDerivAt (fun y => F (pt t y)) (coordPartial 1 F (pt t x)) x := by
  have h1 : HasDerivAt (fun y => pt t y) (pt 0 1) x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_const x t
    · exact hasDerivAt_id' x
  have h2 := hF.hasFDerivAt.comp_hasDerivAt x h1
  have e : pt 0 1 = Pi.single 1 1 := by ext i; fin_cases i <;> simp [pt]
  refine h2.congr_deriv ?_
  rw [e]; rfl

theorem hasDerivAt_tau {F : Coord 2 → ℝ} {t x : ℝ} (hF : DifferentiableAt ℝ F (pt t x)) :
    HasDerivAt (fun s => F (pt s x)) (coordPartial 0 F (pt t x)) t := by
  simpa using hasDerivAt_curve (x := fun _ => x) hF (hasDerivAt_const t x)

theorem hasDerivAt_exp_neg (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_neg t).exp

/-- `Dm F` is the derivative of `F` along `θ = k + e^(−τ)`. -/
theorem hasDerivAt_Dm {F : Coord 2 → ℝ} {k t : ℝ} (hF : DifferentiableAt ℝ F (pt t (k + Real.exp (-t)))) :
    HasDerivAt (fun s => F (pt s (k + Real.exp (-s)))) (Dm F (pt t (k + Real.exp (-t)))) t :=
  (hasDerivAt_curve hF ((hasDerivAt_exp_neg t).const_add k)).congr_deriv (by simp only [Dm, pt_zero]; ring)

/-- `Dp F` is the derivative of `F` along `θ = k − e^(−τ)`. -/
theorem hasDerivAt_Dp {F : Coord 2 → ℝ} {k t : ℝ} (hF : DifferentiableAt ℝ F (pt t (k - Real.exp (-t)))) :
    HasDerivAt (fun s => F (pt s (k - Real.exp (-s)))) (Dp F (pt t (k - Real.exp (-t)))) t :=
  (hasDerivAt_curve hF ((hasDerivAt_exp_neg t).const_sub k)).congr_deriv (by simp only [Dp, pt_zero]; ring)

/-! ## Reflection -/

/-- `(τ, θ) ↦ (τ, −θ)`. -/
def refl (r : Coord 2) : Coord 2 := pt (r 0) (-r 1)

@[simp] theorem refl_pt (t x : ℝ) : refl (pt t x) = pt t (-x) := rfl
@[simp] theorem refl_zero (r : Coord 2) : refl r 0 = r 0 := rfl

theorem contDiff_refl {m : WithTop ℕ∞} : ContDiff ℝ m refl :=
  contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).neg

theorem coordPartial_refl {F : Coord 2 → ℝ} {r : Coord 2} (hF : DifferentiableAt ℝ F (refl r)) :
    coordPartial 0 (fun q => F (refl q)) r = coordPartial 0 F (refl r) ∧
      coordPartial 1 (fun q => F (refl q)) r = -coordPartial 1 F (refl r) := by
  have hr : DifferentiableAt ℝ refl r := (contDiff_refl (m := 1)).differentiable (by norm_num) r
  have hc : DifferentiableAt ℝ (fun q => F (refl q)) r := hF.comp r hr
  have hc' : DifferentiableAt ℝ (fun q => F (refl q)) (pt (r 0) (r 1)) := by rw [pt_eta]; exact hc
  have hF' : DifferentiableAt ℝ F (pt (r 0) (-r 1)) := hF
  constructor
  · have h1 := hasDerivAt_tau hc'
    have h2 := hasDerivAt_tau hF'
    have := h1.unique h2
    rwa [pt_eta] at this
  · have h1 := hasDerivAt_theta hc'
    have h2 := (hasDerivAt_theta hF').scomp (r 1) (hasDerivAt_neg (r 1))
    have := h1.unique h2
    rw [pt_eta] at this
    rw [this]; simp [refl]

theorem Dp_refl {F : Coord 2 → ℝ} {r : Coord 2} (hF : DifferentiableAt ℝ F (refl r)) :
    Dp (fun q => F (refl q)) r = Dm F (refl r) := by
  simp only [Dp, Dm, (coordPartial_refl hF).1, (coordPartial_refl hF).2, refl_zero]; ring

theorem Dm_refl {F : Coord 2 → ℝ} {r : Coord 2} (hF : DifferentiableAt ℝ F (refl r)) :
    Dm (fun q => F (refl q)) r = Dp F (refl r) := by
  simp only [Dp, Dm, (coordPartial_refl hF).1, (coordPartial_refl hF).2, refl_zero]; ring

/-! ## The first-order system -/

/-- The system `Dm a = b₂ J a + (b − a)/2`, `Dp b = a₂ J b + (a − b)/2`, `J(v₁, v₂) = (v₂, −v₁)`, for C² functions on
`{τ > T0}` that are periodic in `θ` with period `ℓ`. -/
structure NullSys (T0 ℓ : ℝ) (a1 a2 b1 b2 : Coord 2 → ℝ) : Prop where
  pos : 0 < ℓ
  sa1 : ∀ r : Coord 2, T0 < r 0 → ContDiffAt ℝ 2 a1 r
  sa2 : ∀ r : Coord 2, T0 < r 0 → ContDiffAt ℝ 2 a2 r
  sb1 : ∀ r : Coord 2, T0 < r 0 → ContDiffAt ℝ 2 b1 r
  sb2 : ∀ r : Coord 2, T0 < r 0 → ContDiffAt ℝ 2 b2 r
  pa1 : ∀ t x, T0 < t → a1 (pt t (x + ℓ)) = a1 (pt t x)
  pa2 : ∀ t x, T0 < t → a2 (pt t (x + ℓ)) = a2 (pt t x)
  pb1 : ∀ t x, T0 < t → b1 (pt t (x + ℓ)) = b1 (pt t x)
  pb2 : ∀ t x, T0 < t → b2 (pt t (x + ℓ)) = b2 (pt t x)
  ea1 : ∀ r : Coord 2, T0 < r 0 → Dm a1 r = a2 r * b2 r + (b1 r - a1 r) / 2
  ea2 : ∀ r : Coord 2, T0 < r 0 → Dm a2 r = -(a1 r * b2 r) + (b2 r - a2 r) / 2
  eb1 : ∀ r : Coord 2, T0 < r 0 → Dp b1 r = b2 r * a2 r + (a1 r - b1 r) / 2
  eb2 : ∀ r : Coord 2, T0 < r 0 → Dp b2 r = -(b1 r * a2 r) + (a2 r - b2 r) / 2

theorem periodic_refl {ℓ T0 : ℝ} {F : Coord 2 → ℝ} (h : ∀ t x, T0 < t → F (pt t (x + ℓ)) = F (pt t x)) (t x : ℝ)
    (ht : T0 < t) : F (refl (pt t (x + ℓ))) = F (refl (pt t x)) := by
  rw [refl_pt, refl_pt, ← h t (-(x + ℓ)) ht]; congr 2; ring

/-- The reflection `θ ↦ −θ` exchanges the two families. -/
theorem NullSys.swap {T0 ℓ : ℝ} {a1 a2 b1 b2 : Coord 2 → ℝ} (h : NullSys T0 ℓ a1 a2 b1 b2) :
    NullSys T0 ℓ (fun r => b1 (refl r)) (fun r => b2 (refl r)) (fun r => a1 (refl r)) (fun r => a2 (refl r)) := by
  have two : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have s : ∀ {F : Coord 2 → ℝ}, (∀ r : Coord 2, T0 < r 0 → ContDiffAt ℝ 2 F r) →
      ∀ r : Coord 2, T0 < r 0 → ContDiffAt ℝ 2 (fun q => F (refl q)) r := fun hF r hr =>
    (hF (refl r) hr).comp r contDiff_refl.contDiffAt
  exact
    { pos := h.pos
      sa1 := s h.sb1, sa2 := s h.sb2, sb1 := s h.sa1, sb2 := s h.sa2
      pa1 := periodic_refl h.pb1, pa2 := periodic_refl h.pb2, pb1 := periodic_refl h.pa1, pb2 := periodic_refl h.pa2
      ea1 := fun r hr => by rw [Dm_refl ((h.sb1 (refl r) hr).differentiableAt two), h.eb1 (refl r) hr]
      ea2 := fun r hr => by rw [Dm_refl ((h.sb2 (refl r) hr).differentiableAt two), h.eb2 (refl r) hr]
      eb1 := fun r hr => by rw [Dp_refl ((h.sa1 (refl r) hr).differentiableAt two), h.ea1 (refl r) hr]
      eb2 := fun r hr => by rw [Dp_refl ((h.sa2 (refl r) hr).differentiableAt two), h.ea2 (refl r) hr] }

end RH.GravityLaw.Gowdy
