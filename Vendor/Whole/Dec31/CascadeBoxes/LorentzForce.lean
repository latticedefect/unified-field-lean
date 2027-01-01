import Mathlib

/-!
# A charge in a field: Hamilton's equations are the Lorentz force

Tom, 2026-12-31: "do all of it". The box is from Emad Mostaque's CASCADE (`Limits.trajectory_iff`). In the tree the coupling `p ↦ p − qA` comes out of the lattice's hops (`RH.ThesisDirac.minimal_coupling`), for waves; this is what it does to a path.

* `elec`, `magn`: `E = −∇φ − ∂_t A`, `B = ∇ × A`, for any potentials that are differentiable along the path.
* **`hamilton_iff_lorentz`**: a path with momentum `p = m v + q A` obeys Hamilton's second equation for `H = |p − qA|²/2m + qφ` iff `m v' = q (E + v × B)`.
* **`work`**: the kinetic energy changes at the rate `q E · v`. **`magnetic_keeps_speed`**: a magnetic field alone never changes the speed.
* **`mass_kept`**: in four dimensions, for `m u' = q F u` with `F` antisymmetric when its index is lowered, `g(u, u)` is constant: the field never changes the mass of the particle.
-/

set_option autoImplicit false

open Matrix

noncomputable section

namespace RH.CascadeBoxes

/-- Space. -/
abbrev V3 := Fin 3 → ℝ

variable (A : ℝ × V3 → V3) (φ : ℝ × V3 → ℝ)

/-- The unit step along the axis `i`, at a fixed time. -/
def ax (i : Fin 3) : ℝ × V3 := (0, Pi.single i 1)

/-- **The electric field.** -/
def elec (r : ℝ × V3) : V3 := fun i => -fderiv ℝ φ r (ax i) - fderiv ℝ A r (1, 0) i

/-- **The magnetic field**, the curl of `A`. -/
def magn (r : ℝ × V3) : V3 := ![fderiv ℝ A r (ax 1) 2 - fderiv ℝ A r (ax 2) 1, fderiv ℝ A r (ax 2) 0 - fderiv ℝ A r (ax 0) 2, fderiv ℝ A r (ax 0) 1 - fderiv ℝ A r (ax 1) 0]

/-- Minus the derivative of `H = |p − qA|²/2m + qφ` in the position. -/
def push (q : ℝ) (v : V3) (r : ℝ × V3) : V3 := fun i => q * ∑ j, v j * fderiv ℝ A r (ax i) j - q * fderiv ℝ φ r (ax i)

variable {A φ}

/-- The potential along the path. -/
theorem along {x v : ℝ → V3} {t : ℝ} (hA : DifferentiableAt ℝ A (t, x t)) (hx : HasDerivAt x (v t) t) :
    HasDerivAt (fun s => A (s, x s)) (fun i => fderiv ℝ A (t, x t) (1, 0) i + ∑ j, v t j * fderiv ℝ A (t, x t) (ax j) i) t := by
  have h := hA.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hx)
  refine h.congr_deriv (funext fun i => ?_)
  have e : ((1 : ℝ), v t) = (1, 0) + ∑ j, v t j • ax j := by
    refine Prod.ext (by simp [ax, Prod.fst_sum]) (funext fun i => ?_)
    fin_cases i <;> simp [ax, Fin.sum_univ_three, Pi.single_apply]
  show fderiv ℝ A (t, x t) (1, v t) i = _
  rw [e, map_add, map_sum]
  simp [Finset.sum_apply]

/-- **The identity behind the force.** -/
theorem push_sub (q : ℝ) (v : V3) (r : ℝ × V3) (i : Fin 3) :
    push A φ q v r i - q * (fderiv ℝ A r (1, 0) i + ∑ j, v j * fderiv ℝ A r (ax j) i) = q * (elec A φ r i + crossProduct v (magn A r) i) := by
  fin_cases i <;> simp [push, elec, magn, crossProduct, Fin.sum_univ_three] <;> ring

/-- **Hamilton's equations of a charge are the Lorentz force.** -/
theorem hamilton_iff_lorentz {m q : ℝ} (hm : m ≠ 0) {x v p : ℝ → V3} (hA : ∀ t, DifferentiableAt ℝ A (t, x t)) (hx : ∀ t, HasDerivAt x (v t) t) (hp : ∀ t, p t = m • v t + q • A (t, x t)) :
    (∀ t, HasDerivAt p (push A φ q (v t) (t, x t)) t) ↔ ∀ t, HasDerivAt v ((q / m) • (elec A φ (t, x t) + crossProduct (v t) (magn A (t, x t)))) t := by
  refine forall_congr' fun t => ?_
  have ha := (along (hA t) (hx t)).const_smul q
  constructor
  · intro h
    have h1 := (h.sub ha).const_smul m⁻¹
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (funext fun i => ?_)
    · show v s = m⁻¹ • (p s - q • A (s, x s))
      rw [hp, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hm, one_smul]
    · have := push_sub (A := A) (φ := φ) q (v t) (t, x t) i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
      rw [this]; field_simp
  · intro h
    have h1 := (h.const_smul m).add ha
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hp s)).congr_deriv (funext fun i => ?_)
    have := push_sub (A := A) (φ := φ) q (v t) (t, x t) i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have e : m * (q / m * (elec A φ (t, x t) i + crossProduct (v t) (magn A (t, x t)) i)) = q * (elec A φ (t, x t) i + crossProduct (v t) (magn A (t, x t)) i) := by field_simp
    rw [e, ← this]; ring

/-- **The work of the field**: only the electric part does any. -/
theorem work {m q : ℝ} (hm : m ≠ 0) {v : ℝ → V3} {E B : V3} {t : ℝ} (h : HasDerivAt v ((q / m) • (E + crossProduct (v t) B)) t) :
    HasDerivAt (fun s => m / 2 * ∑ i, v s i ^ 2) (q * ∑ i, E i * v t i) t := by
  have h1 := hasDerivAt_pi.1 h
  have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) => (h1 i).pow 2).const_mul (m / 2)
  refine h2.congr_deriv ?_
  simp [Fin.sum_univ_three, crossProduct, vecHead, vecTail]
  field_simp
  ring_nf
  try rfl

/-- **A magnetic field alone never changes the speed.** -/
theorem magnetic_keeps_speed {m q : ℝ} (hm : m ≠ 0) {v : ℝ → V3} {B : ℝ → V3} (h : ∀ t, HasDerivAt v ((q / m) • crossProduct (v t) (B t)) t) (s t : ℝ) : ∑ i, v s i ^ 2 = ∑ i, v t i ^ 2 := by
  have h1 : ∀ t, HasDerivAt (fun s => m / 2 * ∑ i, v s i ^ 2) 0 t := fun t => by
    have := work (E := 0) (B := B t) hm (q := q) (t := t) (v := v) (by simpa using h t)
    simpa using this
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) s t
  exact mul_left_cancel₀ (div_ne_zero hm two_ne_zero) h2

/-- **The field never changes the mass**: in any number of dimensions, for a constant symmetric form `g`, a force `u' = F u` with `g F` antisymmetric keeps `g(u, u)`. -/
theorem mass_kept {k : Type*} [Fintype k] (g : Matrix k k ℝ) (hg : gᵀ = g) {F : ℝ → Matrix k k ℝ} (hF : ∀ t, (g * F t)ᵀ = -(g * F t)) {u : ℝ → k → ℝ} (h : ∀ t, HasDerivAt u (F t *ᵥ u t) t) (s t : ℝ) :
    u s ⬝ᵥ (g *ᵥ u s) = u t ⬝ᵥ (g *ᵥ u t) := by
  have h1 : ∀ t, HasDerivAt (fun s => u s ⬝ᵥ (g *ᵥ u s)) 0 t := fun t => by
    have a := hasDerivAt_pi.1 (h t)
    have b : ∀ i, HasDerivAt (fun s => (g *ᵥ u s) i) ((g *ᵥ (F t *ᵥ u t)) i) t := fun i => HasDerivAt.fun_sum fun j _ => (a j).const_mul (g i j)
    have c : HasDerivAt (fun s => u s ⬝ᵥ (g *ᵥ u s)) (∑ i, ((F t *ᵥ u t) i * (g *ᵥ u t) i + u t i * (g *ᵥ (F t *ᵥ u t)) i)) t := HasDerivAt.fun_sum fun i _ => (a i).mul (b i)
    refine c.congr_deriv ?_
    have e1 : ∑ i, (F t *ᵥ u t) i * (g *ᵥ u t) i = u t ⬝ᵥ ((g * F t) *ᵥ u t) := by
      show (F t *ᵥ u t) ⬝ᵥ (g *ᵥ u t) = _
      rw [dotProduct_mulVec, ← mulVec_transpose, hg, mulVec_mulVec, dotProduct_comm]
    have e2 : ∑ i, u t i * (g *ᵥ (F t *ᵥ u t)) i = u t ⬝ᵥ ((g * F t) *ᵥ u t) := by
      show u t ⬝ᵥ _ = _
      rw [mulVec_mulVec]
    have e3 : u t ⬝ᵥ ((g * F t) *ᵥ u t) = -(u t ⬝ᵥ ((g * F t) *ᵥ u t)) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hF, neg_mulVec, neg_dotProduct, dotProduct_comm]
    rw [Finset.sum_add_distrib, e1, e2]; linarith
  exact is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) s t

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.hamilton_iff_lorentz
#print axioms RH.CascadeBoxes.magnetic_keeps_speed
#print axioms RH.CascadeBoxes.mass_kept
