import Vendor.Whole.Dec30.ThesisDirac.WaysField

/-!
# Phases on the ways: the current that turns them, the energy of their triangles, and the vortex

Twenty-sixth file of the folder. The other side of the number on a way.

**Where it was.** Maxwell's energy from the triangles of hops is Tom's: `d4_triangle_maxwell_wick_audit.md` (2 October), 96 triangles at a site and the tensor `4·I₆`, and `D4_LIGHT_FIELD_AND_RICCI_VACUUM_SOURCE.md` (4 October), which finds the four light combinations and eight gapped ones. The count of the triangles is in Lean in ym_gap (`d4_triangles`); new here is their tensor.

* **`open_sent`**, **`phase_load`**: what hops over a way is one number, with the weight as its size and the phase as its angle. The energy changes with the phase by `i` times what is sent.
* **`current_kept`**: if `χ` obeys the operator at a site and `η` obeys it from the other side, what goes out over the 24 ways is what comes in, whatever weights and phases they have.
* **`triangles_are_maxwell`**: the squares of `u·F·w/2` over the 192 corners `u, w` of a site add up to `12 Σ F_μν²`, with no direction set apart. For a field `F` that is antisymmetric it is its flux, and with two orders and three corners to a triangle this is `4·I₆`.
* **`vortex_felt`**: put the electron's two numbers on the ways as phases, `a db`. If the area that three sites joined by ways cut out in the plane of the two numbers is no whole number of turns, no turning of the wave at the sites takes the phases away. One number alone is not felt (`one_number_unseen`).

**What it teaches.** Weight and phase are not two things to put on the ways but the size and the angle of one. Of what hops over a way and back, the part that stays the same when the way is reversed is the load, and the part that changes sign is the current. So the ways carry a metric and a potential of light at once, each with its own source in the same hop.

**Triviality check.** `current_kept` is the operator read from both sides. `triangles_are_maxwell` is one sum over the corners, `48 δδ`, decided.
**Put in:** the energy of the phases. The entropy of a law is for weights that are positive and says nothing of a phase, so the squares of the flux through the triangles are taken for it, as in Tom's notes; that they come from the same action is not shown. And `a db` as the phase: the action gives the current as the source, not the two numbers.

What is not here: Maxwell's equation for the ways solved; that the triangles feel the weights; what a vortex does to the electron's way.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix Filter Topology
open RH.QuarkPair (eg)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## The current -/

section Current

/-- What hops over the way `v` from the site `x`, with its weight and phase: the part of the energy that the phase turns. -/
def sent (ω : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ) (η χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x v : Fin 4 → ℤ) : ℂ :=
  1 / 12 * ((ω x v : ℂ) * z x v) * (η x ⬝ᵥ ((slash v - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ χ (x + v)))

/-- What stays at the site: Wilson's term, less the mass. -/
def stays (ω : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (m : (Fin 4 → ℤ) → ℂ) (x : Fin 4 → ℤ) : ℂ := 1 / 4 * ∑ v ∈ ways, (ω x v : ℂ) - m x

/-- **The energy at a site is what stays and what is sent over the ways.** -/
theorem open_sent (ω : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (m : (Fin 4 → ℤ) → ℂ) (z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ) (η χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) :
    η x ⬝ᵥ openWilson ω m z χ x = stays ω m x * (η x ⬝ᵥ χ x) + ∑ v ∈ ways, sent ω z η χ x v := by
  rw [open_is_linear, stays, sub_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [wayLoad, sent, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]; ring

/-- **Weight and phase are the two sides of one number on the way.** Turn the phase of the way `v` at `x` by `θ`: what is sent there turns with it, so the energy changes at the rate `i` times what is sent. That is the current of the way. The load is the change with the weight. -/
theorem phase_load (ω : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ) (z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ) (η χ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x v : Fin 4 → ℤ) :
    HasDerivAt (fun θ : ℂ => sent ω (fun x v => Complex.exp (Complex.I * θ) * z x v) η χ x v) (Complex.I * sent ω z η χ x v) 0 := by
  have E : HasDerivAt (fun θ : ℂ => Complex.exp (Complex.I * θ)) Complex.I 0 := by
    refine ((hasDerivAt_id (0 : ℂ)).const_mul Complex.I).cexp.congr_deriv ?_; simp
  have := E.mul_const (sent ω z η χ x v)
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
  simp only [sent]; ring

/-- **Nothing is lost at a site**: if `χ` obeys the operator at `x`, and `η` obeys it from the other side, what is sent out over the 24 ways is what comes in over them, whatever weights and phases they have. -/
theorem current_kept {ω : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ} {m : (Fin 4 → ℤ) → ℂ} {z : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℂ} {η χ : (Fin 4 → ℤ) → Fin 4 → ℂ} {x : Fin 4 → ℤ} (hχ : openWilson ω m z χ x = 0)
    (hη : stays ω m x • η x + ∑ v ∈ ways, (1 / 12 * ((ω (x - v) v : ℂ) * z (x - v) v)) • (η (x - v) ᵥ* (slash v - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) = 0) :
    ∑ v ∈ ways, sent ω z η χ x v = ∑ v ∈ ways, sent ω z η χ (x - v) v := by
  have a := open_sent ω m z η χ x
  rw [hχ, dotProduct_zero] at a
  have b := congrArg (fun f => f ⬝ᵥ χ x) hη
  simp only [add_dotProduct, zero_dotProduct, smul_dotProduct, smul_eq_mul, sum_dotProduct] at b
  have s : ∀ v, sent ω z η χ (x - v) v = 1 / 12 * ((ω (x - v) v : ℂ) * z (x - v) v) * ((η (x - v) ᵥ* (slash v - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) ⬝ᵥ χ x) := fun v => by
    rw [sent, sub_add_cancel, Matrix.dotProduct_mulVec]
  simp only [s]; linear_combination -a - b

end Current

/-! ## The energy of the phases: the triangles of hops -/

section Triangles

/-- The triangles of hops at a site: two ways whose difference is a way. -/
def corners : Finset ((Fin 4 → ℤ) × (Fin 4 → ℤ)) := (ways ×ˢ ways).filter fun p => p.2 - p.1 ∈ ways

theorem corners_card : corners.card = 192 := by decide +kernel

theorem corners_even (μ ν α β : Fin 4) : ∑ p ∈ corners, p.1 μ * p.2 ν * (p.1 α * p.2 β) = if μ = α ∧ ν = β then 48 else 0 := by
  revert μ ν α β; decide +kernel

/-- **The triangles of hops see a field alike in all directions.** For a field `F` that is the same everywhere, the squares of its flux through the 192 corners add up to `12 Σ F_μν²`: Maxwell's energy, with no direction set apart. This is Tom's tensor `4·I₆` of 2 October. -/
theorem triangles_are_maxwell (F : Matrix (Fin 4) (Fin 4) ℝ) : ∑ p ∈ corners, ((∑ μ, ∑ ν, F μ ν * ((p.1 μ : ℝ) * p.2 ν)) / 2) ^ 2 = 12 * ∑ μ, ∑ ν, F μ ν ^ 2 := by
  have f : ∀ μ ν α β, ∑ p ∈ corners, ((p.1 μ : ℝ) * p.2 ν * (p.1 α * p.2 β)) = if μ = α ∧ ν = β then 48 else 0 := fun μ ν α β => by exact_mod_cast corners_even μ ν α β
  have e : ∑ p ∈ corners, ((∑ μ, ∑ ν, F μ ν * ((p.1 μ : ℝ) * p.2 ν)) / 2) ^ 2 = ∑ μ, ∑ ν, ∑ α, ∑ β, F μ ν * F α β / 4 * ∑ p ∈ corners, ((p.1 μ : ℝ) * p.2 ν * (p.1 α * p.2 β)) := by
    simp only [Finset.mul_sum]
    have c : ∀ p : (Fin 4 → ℤ) × (Fin 4 → ℤ), ((∑ μ, ∑ ν, F μ ν * ((p.1 μ : ℝ) * p.2 ν)) / 2) ^ 2 = ∑ μ, ∑ ν, ∑ α, ∑ β, F μ ν * F α β / 4 * ((p.1 μ : ℝ) * p.2 ν * (p.1 α * p.2 β)) := fun p => by
      rw [div_pow, sq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun β _ => by ring
    rw [Finset.sum_congr rfl fun p _ => c p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
  rw [e]; simp only [f]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_eq_single μ (fun α _ h => Finset.sum_eq_zero fun β _ => by rw [if_neg fun c => h c.1.symm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single ν (fun β _ h => by rw [if_neg fun c => h c.2.symm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, rfl⟩]
  ring

end Triangles

/-! ## The vortex on the ways -/

section Vortex

/-- **What cannot be taken away.** If the phases on the ways could be taken away by turning the wave at every site, they would give nothing round any three sites. -/
theorem flux_stays {X : Type*} {z : X → X → ℂ} {g : X → ℝ} (h : ∀ x y, z x y = Complex.exp ((g y - g x : ℝ) * Complex.I)) (x y w : X) : z x y * z y w * z w x = 1 := by
  rw [h, h, h, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring

/-- **The electron feels the vortex.** Put the two numbers of its field on the ways as phases. If three sites are joined by ways, and the area that they cut out in the plane of the two numbers, times the strength, is no whole number of full turns, then no turning of the wave at the sites takes the phases away from the ways. -/
theorem vortex_felt {θ : ℝ} {a b : (Fin 4 → ℤ) → ℝ} {x y w : Fin 4 → ℤ} (h1 : y - x ∈ ways) (h2 : w - y ∈ ways) (h3 : x - w ∈ ways) (h : ∀ n : ℤ, θ * cut a b x y w ≠ n * (2 * Real.pi)) :
    ¬ ∃ g : (Fin 4 → ℤ) → ℝ, ∀ x, ∀ v ∈ ways, turnBy θ a b x (x + v) = Complex.exp ((g (x + v) - g x : ℝ) * Complex.I) := by
  rintro ⟨g, hg⟩
  have e1 := hg x _ h1; have e2 := hg y _ h2; have e3 := hg w _ h3
  rw [add_sub_cancel] at e1 e2 e3
  have := flux_is_area θ a b x y w
  rw [e1, e2, e3, flux_stays (z := fun x y => Complex.exp ((g y - g x : ℝ) * Complex.I)) (g := g) (fun _ _ => rfl) x y w, eq_comm, Complex.exp_eq_one_iff] at this
  obtain ⟨n, hn⟩ := this
  refine h n ?_
  have i : ((θ * cut a b x y w : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero; rw [hn]; push_cast; ring
  exact_mod_cast i

end Vortex

end RH.ThesisDirac
