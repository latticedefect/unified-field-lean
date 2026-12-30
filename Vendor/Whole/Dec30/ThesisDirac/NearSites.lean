import Vendor.Whole.Dec30.ThesisDirac.ElectronRing

/-!
# Curvature that spreads: a cost for two neighbouring networks to differ

Tom, 2026-12-30: "Let curvature spread / I add a cost between neighbouring sites, starting from chapter 12's gradient terms". Twentieth file of the folder. In `SiteEquation.lean` every site answers for itself, so the curvature stays where the matter is.

**Where it was.** Tom's chapter 12 §12.2.1a (receipt 191) has the term: a free energy of fields `Φ_a`, among them the shares `p_r` of the phases with `Σ p_r = 1`, with gradient penalties `K_a|∇Φ_a|²/2`. The weights of the roads are such shares. The tree's action of a Ricci step measures the way from the old network by its relative entropy (`RH.ChemicalPotential.stepAction`). New here: the same entropy, taken to the networks of the neighbours, and what follows.

* **`nearAction`**: the action of `SiteEquation.lean`, where of the entropy `1/h` to the site's own old network the share `K` goes to the old network of each neighbour (`near_shares`).
* **`near_equation`**: its only least. If all networks are one law with a field on the roads, `e^{−ψ}` (`bentLaw`), the least is that law with the field `ψ + h(K Σ(ψ_neighbour − ψ) + m) − log(1 − hκ)`. So the field makes a step of the heat equation with matter and curvature as sources, exactly, however large the differences are.
* **`near_rest`**: a site rests exactly if spread, matter and the cost of its curvature add up to one number on all roads in use: Poisson's equation on the lattice.
* **`entropy_is_gradient`**: for small fields the entropy between two networks is half the variance of the difference, `t²/2 · Var(a − b)`. So the cost is chapter 12's gradient term, with the part taken off that all roads share and that no network can feel (`bent_eq_iff`).
* **`gauss`**: what spreads into a finite region comes through its surface. **`closed_space`**: over a lattice closed on itself the sources of a field at rest add up to nothing. **`no_end`**: around matter that is nowhere negative the field at rest is not zero at infinitely many sites. **`reaches`**: it is positive at every site that can be reached from the matter over the 24 ways.
* **`rest_below`**: under every field that is too strong there is a field at rest, also when the source grows with the field.

**What it teaches.** The term that was missing needs no new quantity. The entropy that already says how far a site may move in one step also says how far it may be from its neighbours, and then the logarithms of the weights obey a linear equation. Nothing holds the field back at a distance: it has no range of its own, because the entropy is to the old network and not to a fixed one.

**Triviality check.** `near_equation` is `site_equation` once the entropies to several weighed laws are added up: each is the entropy to the common law and a mean of its field. `gauss` is a sum in which every way inside is counted once each way. The content is that the two together give a linear equation on the nose.
**Put in:** the share `K`, one number, as `γ` before it; that the entropy is to the neighbours' old networks; that all networks have the same roads; the 24 ways of the one operator as the neighbours. For the shares to be positive `24hK` has to be less than 1; the theorem does not need it.
**The curvature.** `near_equation` has it at its value in the old network. How it changes with the field is not worked out here, and it could give the field a range, or make it grow.
**Tested outside Lean:** the least against 1,500 other laws on the roads at 197 with random fields, curvatures and matter; the entropy against half the variance.

What is not here: how fast the field settles; waves of the field in time, since time is one of the four directions of the lattice here and the steps of the flow are another.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open RH.ChemicalPotential Filter Topology
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## A law with its roads weighed -/

section Law

variable {E : Type*} [Fintype E] {h K : ℝ} {κ m p : E → ℝ}

/-- The law `p` with the road `e` weighed by `e^{−ψ e}`. The number `ψ e` is the field on the road. -/
def bentLaw (p ψ : E → ℝ) (e : E) : ℝ := Real.exp (-ψ e) * p e / ∑ f, Real.exp (-ψ f) * p f

theorem bent_mass (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) (ψ : E → ℝ) : 0 < ∑ f, Real.exp (-ψ f) * p f := by
  have n : ∀ f ∈ Finset.univ, 0 ≤ Real.exp (-ψ f) * p f := fun f _ => mul_nonneg (Real.exp_pos _).le (hp f)
  refine lt_of_le_of_ne (Finset.sum_nonneg n) fun h0 => ?_
  have z := (Finset.sum_eq_zero_iff_of_nonneg n).1 h0.symm
  have : ∑ e, p e = 0 := Finset.sum_eq_zero fun e he => (mul_eq_zero.1 (z e he)).resolve_left (Real.exp_pos _).ne'
  rw [hs] at this; exact one_ne_zero this

theorem bent_isLaw (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) (ψ : E → ℝ) : IsLaw p (bentLaw p ψ) where
  nonneg e := div_nonneg (mul_nonneg (Real.exp_pos _).le (hp e)) (bent_mass hp hs ψ).le
  total := by unfold bentLaw; rw [← Finset.sum_div, div_self (bent_mass hp hs ψ).ne']
  supp e he := by unfold bentLaw; rw [he, mul_zero, zero_div]

/-- The relative entropy to a weighed law is the one to the old law, the mean of the field, and a number that does not depend on `x`. -/
theorem relEnt_bent (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) (ψ : E → ℝ) {x : E → ℝ} (hx : IsLaw p x) :
    relEnt x (bentLaw p ψ) = relEnt x p + ∑ e, ψ e * x e + Real.log (∑ f, Real.exp (-ψ f) * p f) := by
  have Z := bent_mass hp hs ψ
  have key : ∀ e, x e * Real.log (x e / bentLaw p ψ e) = x e * Real.log (x e / p e) + ψ e * x e + x e * Real.log (∑ f, Real.exp (-ψ f) * p f) := fun e => by
    by_cases h0 : x e = 0
    · simp [h0]
    · have pe : p e ≠ 0 := fun h1 => h0 (hx.supp e h1)
      have q : x e / bentLaw p ψ e = x e / p e * Real.exp (ψ e) * ∑ f, Real.exp (-ψ f) * p f := by
        rw [bentLaw, Real.exp_neg]; have := (Real.exp_pos (ψ e)).ne'; have := Z.ne'; field_simp
      rw [q, Real.log_mul (mul_ne_zero (div_ne_zero h0 pe) (Real.exp_pos _).ne') Z.ne', Real.log_mul (div_ne_zero h0 pe) (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [relEnt, Finset.sum_congr rfl fun e _ => key e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hx.total, one_mul, relEnt]

/-- **Two fields weigh the law alike exactly if they differ by one number** on all roads in use. -/
theorem bent_eq_iff (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) (ψ ψ' : E → ℝ) : bentLaw p ψ' = bentLaw p ψ ↔ ∃ Λ : ℝ, ∀ e, p e ≠ 0 → ψ' e - ψ e = Λ := by
  have Z := bent_mass hp hs ψ; have Z' := bent_mass hp hs ψ'
  constructor
  · intro H
    refine ⟨Real.log (∑ f, Real.exp (-ψ f) * p f) - Real.log (∑ f, Real.exp (-ψ' f) * p f), fun e he => ?_⟩
    have c := congrFun H e
    rw [bentLaw, bentLaw, div_eq_div_iff Z'.ne' Z.ne'] at c
    have c2 : Real.exp (-ψ' e) * ∑ f, Real.exp (-ψ f) * p f = Real.exp (-ψ e) * ∑ f, Real.exp (-ψ' f) * p f := mul_right_cancel₀ he (by linarith)
    have l := congrArg Real.log c2
    rw [Real.log_mul (Real.exp_pos _).ne' Z.ne', Real.log_mul (Real.exp_pos _).ne' Z'.ne', Real.log_exp, Real.log_exp] at l
    linarith
  · rintro ⟨Λ, H⟩
    have t : ∀ e, Real.exp (-ψ' e) * p e = Real.exp (-Λ) * (Real.exp (-ψ e) * p e) := fun e => by
      by_cases he : p e = 0
      · rw [he]; ring
      · rw [← mul_assoc, ← Real.exp_add]; congr 2; linarith [H e he]
    funext e
    rw [bentLaw, bentLaw, t, Finset.sum_congr rfl fun f _ => t f, ← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem siteLaw_bent (hk : ∀ e, 0 < 1 - h * κ e) : siteLaw h κ m p = bentLaw p fun e => h * m e - Real.log (1 - h * κ e) := by
  have t : ∀ e, Real.exp (-(h * m e - Real.log (1 - h * κ e))) = (1 - h * κ e) * Real.exp (-(h * m e)) := fun e => by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (hk e)]
  funext e; simp only [siteLaw, bentLaw, t]

/-! ## The action with neighbours -/

/-- **The action of a site that has neighbours.** The action of `SiteEquation.lean`, where of the relative entropy to the site's own old network, `1/h`, the share `K` goes to the old network of each neighbour. -/
def nearAction {V : Type*} (h K : ℝ) (κ m own : E → ℝ) (S : Finset V) (q : V → E → ℝ) (x : E → ℝ) : ℝ := siteAction h κ m own x + K * ∑ v ∈ S, (relEnt x (q v) - relEnt x own)

theorem near_shares {V : Type*} (h K : ℝ) (κ m own : E → ℝ) (S : Finset V) (q : V → E → ℝ) (x : E → ℝ) :
    nearAction h K κ m own S q x = ∑ e, stepCost h (κ e) * x e + ∑ e, m e * x e + (1 / h - S.card * K) * relEnt x own + K * ∑ v ∈ S, relEnt x (q v) := by
  rw [nearAction, siteAction, stepAction, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring

/-- **The step of a site that has neighbours.** If all networks are the law `p` with fields `ψ₀` and `ψ v` on the roads, the only least is `p` with the field `ψ₀ + h (K Σ (ψ v − ψ₀) + m) − log (1 − hκ)`: a step of the heat equation, with matter and curvature as sources, exactly and for differences of any size. -/
theorem near_equation {V : Type*} (hh : 0 < h) (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) (S : Finset V) (ψ₀ : E → ℝ) (ψ : V → E → ℝ) :
    let new := bentLaw p fun e => ψ₀ e + h * (K * ∑ v ∈ S, (ψ v e - ψ₀ e) + m e) - Real.log (1 - h * κ e)
    let A := nearAction h K κ m (bentLaw p ψ₀) S fun v => bentLaw p (ψ v)
    IsLaw p new ∧ ∀ x, IsLaw p x → A new ≤ A x ∧ (A x = A new ↔ x = new) := by
  intro new A
  set M : E → ℝ := fun e => m e + ψ₀ e / h + K * ∑ v ∈ S, (ψ v e - ψ₀ e) with hM
  have n : new = siteLaw h κ M p := by
    rw [siteLaw_bent hk]
    exact congrArg (bentLaw p) (funext fun e => by simp only [hM]; field_simp; ring)
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, IsLaw p x → A x = siteAction h κ M p x + c := by
    refine ⟨Real.log (∑ f, Real.exp (-ψ₀ f) * p f) / h + K * ∑ v ∈ S, (Real.log (∑ f, Real.exp (-ψ v f) * p f) - Real.log (∑ f, Real.exp (-ψ₀ f) * p f)), fun x hx => ?_⟩
    have a : ∑ e, M e * x e = ∑ e, m e * x e + (∑ e, ψ₀ e * x e) / h + K * ∑ v ∈ S, (∑ e, ψ v e * x e - ∑ e, ψ₀ e * x e) := by
      have : ∑ v ∈ S, (∑ e, ψ v e * x e - ∑ e, ψ₀ e * x e) = ∑ e, (∑ v ∈ S, (ψ v e - ψ₀ e)) * x e := by
        simp only [← Finset.sum_sub_distrib, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun v _ => by ring
      rw [this, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by simp only [hM]; ring
    have b : ∑ v ∈ S, (relEnt x (bentLaw p (ψ v)) - relEnt x (bentLaw p ψ₀)) = ∑ v ∈ S, (∑ e, ψ v e * x e - ∑ e, ψ₀ e * x e) + ∑ v ∈ S, (Real.log (∑ f, Real.exp (-ψ v f) * p f) - Real.log (∑ f, Real.exp (-ψ₀ f) * p f)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by rw [relEnt_bent hp hs _ hx, relEnt_bent hp hs _ hx]; ring
    simp only [A, nearAction, siteAction, stepAction]
    rw [a, b, relEnt_bent hp hs _ hx]; ring
  obtain ⟨law, least⟩ := site_equation (κ := κ) (m := M) hh hk hp hs
  rw [← n] at law least
  refine ⟨law, fun x hx => ?_⟩
  obtain ⟨le, eq⟩ := least x hx
  rw [hc _ law, hc x hx]
  exact ⟨by linarith, ⟨fun h => eq.1 (by linarith), fun h => by rw [h]⟩⟩

/-- **When a site with neighbours rests**: exactly if on all its roads in use the spread from the neighbours, the matter and the cost of the curvature add up to one number. This is Poisson's equation for the field of the roads, with matter and curvature as its sources. -/
theorem near_rest {V : Type*} (hh : 0 < h) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) (S : Finset V) (ψ₀ : E → ℝ) (ψ : V → E → ℝ) :
    bentLaw p (fun e => ψ₀ e + h * (K * ∑ v ∈ S, (ψ v e - ψ₀ e) + m e) - Real.log (1 - h * κ e)) = bentLaw p ψ₀ ↔
      ∃ Λ : ℝ, ∀ e, p e ≠ 0 → K * ∑ v ∈ S, (ψ v e - ψ₀ e) + m e + stepCost h (κ e) = Λ := by
  rw [bent_eq_iff hp hs]
  have t : ∀ e, ψ₀ e + h * (K * ∑ v ∈ S, (ψ v e - ψ₀ e) + m e) - Real.log (1 - h * κ e) - ψ₀ e = h * (K * ∑ v ∈ S, (ψ v e - ψ₀ e) + m e + stepCost h (κ e)) := fun e => by
    rw [stepCost]; field_simp; ring
  simp only [t]
  exact ⟨fun ⟨Λ, H⟩ => ⟨Λ / h, fun e he => by rw [eq_div_iff hh.ne']; linarith [H e he]⟩, fun ⟨Λ, H⟩ => ⟨h * Λ, fun e he => by rw [H e he]⟩⟩

/-! ## For small differences the cost is chapter 12's gradient term -/

theorem bent_flat (hs : ∑ e, p e = 1) (a : E → ℝ) : bentLaw p (fun e => 0 * a e) = p := by
  funext e; simp [bentLaw, hs]

theorem mean_slope (hs : ∑ e, p e = 1) (a c : E → ℝ) : HasDerivAt (fun t : ℝ => ∑ e, c e * bentLaw p (fun e => t * a e) e) ((∑ e, a e * p e) * (∑ e, c e * p e) - ∑ e, c e * a e * p e) 0 := by
  have s : ∀ e, HasDerivAt (fun t : ℝ => c e * bentLaw p (fun e => t * a e) e) (c e * (p e * (∑ f, a f * p f - a e))) 0 := fun e => by
    have := (site_flow (κ := fun _ => 0) (m := a) hs e).const_mul (c e)
    simp only [zero_add] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show c e * bentLaw p (fun e => t * a e) e = c e * siteLaw t (fun _ => 0) a p e
    rw [siteLaw_bent (fun _ => by norm_num)]; simp
  refine (HasDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) => s e).congr_deriv ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring

/-- The logarithm of the whole weight, to the second order. -/
theorem logZ_second (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) (a : E → ℝ) :
    Tendsto (fun t : ℝ => (Real.log (∑ f, Real.exp (-(t * a f)) * p f) + t * ∑ e, a e * p e) / t ^ 2) (𝓝[≠] 0) (𝓝 ((∑ e, a e * a e * p e - (∑ e, a e * p e) * ∑ e, a e * p e) / 2)) := by
  have Z : ∀ t : ℝ, 0 < ∑ f, Real.exp (-(t * a f)) * p f := fun t => bent_mass hp hs fun e => t * a e
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.log (∑ f, Real.exp (-(t * a f)) * p f) + t * ∑ e, a e * p e) (-∑ e, a e * bentLaw p (fun e => t * a e) e + ∑ e, a e * p e) t := fun t => by
    have e1 : HasDerivAt (fun t : ℝ => ∑ f, Real.exp (-(t * a f)) * p f) (∑ f, -(a f * (Real.exp (-(t * a f)) * p f))) t := HasDerivAt.fun_sum fun f _ => by
      refine ((((hasDerivAt_id t).mul_const (a f)).neg.exp).mul_const (p f)).congr_deriv ?_; simp; ring
    refine ((e1.log (Z t).ne').add ((hasDerivAt_id t).mul_const _)).congr_deriv ?_
    rw [one_mul]; congr 1
    rw [Finset.sum_neg_distrib, neg_div, Finset.sum_div]; congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [bentLaw]; ring
  have g : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := fun t => by simpa using hasDerivAt_pow 2 t
  refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall d) (Eventually.of_forall g) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_ne_zero two_ne_zero ht
  · have := (d 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); simpa [hs] using this
  · have := (g 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); simpa using this
  · have s := (hasDerivAt_iff_tendsto_slope.1 (mean_slope hs a a)).const_mul (-(1 / 2 : ℝ))
    refine (s.congr' ?_).trans (le_of_eq (by congr 1; ring))
    filter_upwards [self_mem_nhdsWithin] with t ht
    have t0 : t ≠ 0 := ht
    rw [slope_def_field, bent_flat hs]; field_simp; ring

/-- **The cost of two neighbouring networks to differ is a gradient term.** For small fields `t a`, `t b` on the roads the relative entropy is `t²/2` times the variance of `a − b`: the square of the difference, with the part taken off that is the same on all roads. This is `K|∇Φ|²/2` of Tom's chapter 12 §12.2.1a, there for the shares of the phases. -/
theorem entropy_is_gradient (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) (a b : E → ℝ) :
    Tendsto (fun t : ℝ => relEnt (bentLaw p fun e => t * a e) (bentLaw p fun e => t * b e) / t ^ 2) (𝓝[≠] 0) (𝓝 ((∑ e, (a e - b e) ^ 2 * p e - (∑ e, (a e - b e) * p e) ^ 2) / 2)) := by
  have s := hasDerivAt_iff_tendsto_slope.1 (mean_slope hs a fun e => b e - a e)
  have L := (s.add (logZ_second hp hs b)).sub (logZ_second hp hs a)
  refine (L.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have t0 : t ≠ 0 := ht
    have x := bent_isLaw hp hs fun e => t * a e
    have r := relEnt_bent hp hs (fun e => t * b e) x
    have z := relEnt_bent hp hs (fun e => t * a e) x
    rw [(relEnt_eq_zero_iff x.nonneg x.nonneg (fun _ h => h) rfl).2 rfl] at z
    have l : ∀ c : E → ℝ, ∑ e, t * c e * bentLaw p (fun e => t * a e) e = t * ∑ e, c e * bentLaw p (fun e => t * a e) e := fun c => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    rw [l] at r z
    have u : relEnt (bentLaw p fun e => t * a e) (bentLaw p fun e => t * b e) = t * ∑ e, b e * bentLaw p (fun e => t * a e) e - t * ∑ e, a e * bentLaw p (fun e => t * a e) e
        + Real.log (∑ f, Real.exp (-(t * b f)) * p f) - Real.log (∑ f, Real.exp (-(t * a f)) * p f) := by linarith
    rw [u, slope_def_field, bent_flat hs]
    simp only [sub_mul, Finset.sum_sub_distrib]; field_simp; ring
  · congr 1
    have e1 : ∑ e, (a e - b e) ^ 2 * p e = ∑ e, a e * a e * p e - 2 * ∑ e, a e * b e * p e + ∑ e, b e * b e * p e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
    have e2 : ∑ e, (b e - a e) * a e * p e = ∑ e, a e * b e * p e - ∑ e, a e * a e * p e := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
    have e3 : ∑ e, (b e - a e) * p e = ∑ e, b e * p e - ∑ e, a e * p e := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
    have e4 : ∑ e, (a e - b e) * p e = ∑ e, a e * p e - ∑ e, b e * p e := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
    rw [e1, e2, e3, e4]; ring

end Law

/-! ## What spreads over the lattice -/

section Lattice

variable {X : Type*} [AddCommGroup X]

/-- What a number at every site gets from its 24 neighbours. With `d` the sites may be the lattice itself or a lattice closed on itself. -/
def spread (d : (Fin 4 → ℤ) → X) (u : X → ℝ) (x : X) : ℝ := ∑ v ∈ ways, (u (x + d v) - u x)

theorem ways_neg : ∀ v ∈ ways, -v ∈ ways := by decide +kernel

theorem ways_self : ∀ v ∈ ways, -v ≠ v := by decide +kernel

theorem spread_lin (d : (Fin 4 → ℤ) → X) (α β : ℝ) (u w : X → ℝ) (x : X) : spread d (fun y => α * u y + β * w y) x = α * spread d u x + β * spread d w x := by
  simp only [spread, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring

theorem spread_mean (d : (Fin 4 → ℤ) → X) (u : X → ℝ) (x : X) : spread d u x = ∑ v ∈ ways, u (x + d v) - 24 * u x := by
  rw [spread, Finset.sum_sub_distrib, Finset.sum_const, ways_card, nsmul_eq_mul]; norm_num

/-- **Gauss's law.** What spreads into a finite region comes through its surface: over the ways inside, all cancels. -/
theorem gauss [DecidableEq X] {d : (Fin 4 → ℤ) → X} (hd : ∀ v, d (-v) = -d v) (u : X → ℝ) (Ω : Finset X) :
    ∑ x ∈ Ω, spread d u x = ∑ x ∈ Ω, ∑ v ∈ ways with x + d v ∉ Ω, (u (x + d v) - u x) := by
  have inside : ∑ x ∈ Ω, ∑ v ∈ ways with x + d v ∈ Ω, (u (x + d v) - u x) = 0 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_involution (fun a _ => ⟨a.1 + d a.2, -a.2⟩) ?_ ?_ ?_ ?_
    · intro a _; simp only [hd, add_neg_cancel_right]; ring
    · intro a ha _ h
      have := congrArg (fun s : (_ : X) × (Fin 4 → ℤ) => s.2) h
      exact ways_self a.2 (Finset.mem_filter.1 (Finset.mem_sigma.1 ha).2).1 this
    · intro a ha
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 ha
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h2
      exact Finset.mem_sigma.2 ⟨h4, Finset.mem_filter.2 ⟨ways_neg _ h3, by simpa only [hd, add_neg_cancel_right] using h1⟩⟩
    · intro a _; simp only [hd, add_neg_cancel_right, neg_neg, Sigma.eta]
  have split : ∀ x, spread d u x = ∑ v ∈ ways with x + d v ∈ Ω, (u (x + d v) - u x) + ∑ v ∈ ways with x + d v ∉ Ω, (u (x + d v) - u x) := fun x =>
    (Finset.sum_filter_add_sum_filter_not ways (fun v => x + d v ∈ Ω) _).symm
  rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_add_distrib, inside, zero_add]

/-- **A closed space with matter in it cannot rest**: over a finite lattice closed on itself nothing is gained by spreading, so the source must add up to nothing. -/
theorem closed_space [Fintype X] {d : (Fin 4 → ℤ) → X} (hd : ∀ v, d (-v) = -d v) {u ρ : X → ℝ} {K : ℝ} (h : ∀ x, K * spread d u x = -ρ x) : ∑ x, ρ x = 0 := by
  classical
  have g := gauss hd u Finset.univ
  simp only [Finset.mem_univ, not_true_eq_false, Finset.filter_false, Finset.sum_empty, Finset.sum_const_zero] at g
  have : ∑ x, ρ x = -(K * ∑ x, spread d u x) := by rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by linarith [h x]
  rw [this, g, mul_zero, neg_zero]

/-- **The field of matter has no end**: if there is any matter and none of it is negative, the field at rest is not zero at infinitely many sites. -/
theorem no_end {d : (Fin 4 → ℤ) → X} (hd : ∀ v, d (-v) = -d v) {u ρ : X → ℝ} {K : ℝ} (h : ∀ x, K * spread d u x = -ρ x) (h0 : ∀ x, 0 ≤ ρ x) {x₀ : X} (hx : 0 < ρ x₀) :
    (Function.support u).Infinite := by
  classical
  intro fin
  set A := fin.toFinset with hA
  have mA : ∀ x, x ∈ A ↔ u x ≠ 0 := fun x => by rw [hA, Set.Finite.mem_toFinset, Function.mem_support]
  set Ω := A ∪ A.biUnion fun x => ways.image fun v => x + d v with hΩ
  have near : ∀ x v, u x ≠ 0 → v ∈ ways → x + d v ∈ Ω := fun x v hu hv => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, (mA x).2 hu, Finset.mem_image_of_mem _ hv⟩)
  have away : ∀ x v, v ∈ ways → x + d v ∉ Ω → u (x + d v) = 0 ∧ u x = 0 := fun x v hv hn =>
    ⟨by_contra fun hu => hn (Finset.mem_union_left _ ((mA _).2 hu)), by_contra fun hu => hn (near x v hu hv)⟩
  have flux : ∑ x ∈ Ω, spread d u x = 0 := by
    rw [gauss hd]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨hv, hn⟩ := Finset.mem_filter.1 hv
    obtain ⟨a, b⟩ := away x v hv hn
    rw [a, b, sub_zero]
  have tot : ∑ x ∈ Ω, ρ x = 0 := by
    have : ∑ x ∈ Ω, ρ x = -(K * ∑ x ∈ Ω, spread d u x) := by rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by linarith [h x]
    rw [this, flux, mul_zero, neg_zero]
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => h0 x).1 tot
  by_cases hin : x₀ ∈ Ω
  · exact hx.ne' (z x₀ hin)
  · have u0 : u x₀ = 0 := by_contra fun hu => hin (Finset.mem_union_left _ ((mA _).2 hu))
    have un : ∀ v ∈ ways, u (x₀ + d v) = 0 := fun v hv => by_contra fun hu => hin (by have := near _ (-v) hu (ways_neg v hv); rwa [hd, add_neg_cancel_right] at this)
    have : spread d u x₀ = 0 := Finset.sum_eq_zero fun v hv => by rw [un v hv, u0, sub_zero]
    have := h x₀; rw [‹spread d u x₀ = 0›, mul_zero] at this; linarith

/-- **The field is there at every site that can be reached from the matter**, however far. -/
theorem reaches {d : (Fin 4 → ℤ) → X} (hd : ∀ v, d (-v) = -d v) {u ρ : X → ℝ} {K : ℝ} (hK : 0 < K) (h : ∀ x, K * spread d u x = -ρ x) (h0 : ∀ x, 0 ≤ ρ x) (hu : ∀ x, 0 ≤ u x) {x₀ x : X} (hx : 0 < ρ x₀)
    (path : Relation.ReflTransGen (fun a b => ∃ v ∈ ways, b = a + d v) x₀ x) : 0 < u x := by
  have zero : ∀ y, u y = 0 → ρ y = 0 ∧ ∀ v ∈ ways, u (y + d v) = 0 := fun y hy => by
    have s : spread d u y = ∑ v ∈ ways, u (y + d v) := by rw [spread_mean, hy, mul_zero, sub_zero]
    have n : 0 ≤ ∑ v ∈ ways, u (y + d v) := Finset.sum_nonneg fun v _ => hu _
    have e := h y
    have k := mul_nonneg hK.le n
    rw [s] at e
    have r : ρ y = 0 := le_antisymm (by linarith) (h0 y)
    have t : ∑ v ∈ ways, u (y + d v) = 0 := by rw [r, neg_zero] at e; exact (mul_eq_zero.1 e).resolve_left hK.ne'
    exact ⟨r, (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hu _).1 t⟩
  induction path with
  | refl => exact lt_of_le_of_ne (hu _) fun e => hx.ne' (zero _ e.symm).1
  | tail _ step ih =>
    obtain ⟨v, hv, rfl⟩ := step
    refine lt_of_le_of_ne (hu _) fun e => ih.ne' ?_
    have := (zero _ e.symm).2 (-v) (ways_neg v hv)
    rwa [hd, add_neg_cancel_right] at this

/-- **A field at rest exists under every field that is too strong.** The source may depend on the field, if it does not fall with it. -/
theorem rest_below {d : (Fin 4 → ℤ) → X} {K : ℝ} (hK : 0 < K) {F : X → ℝ → ℝ} (F0 : ∀ x, 0 ≤ F x 0) (mono : ∀ x, Monotone (F x)) {G : X → ℝ} (hG : ∀ x, 0 ≤ G x)
    (above : ∀ x, K * spread d G x ≤ -F x (G x)) : ∃ u : X → ℝ, (∀ x, 0 ≤ u x ∧ u x ≤ G x) ∧ ∀ x, K * spread d u x = -F x (u x) := by
  set T : (X → ℝ) → X → ℝ := fun u x => (∑ v ∈ ways, u (x + d v) + F x (u x) / K) / 24 with hT
  have Tm : Monotone T := fun u w h x => by
    have a : ∑ v ∈ ways, u (x + d v) ≤ ∑ v ∈ ways, w (x + d v) := Finset.sum_le_sum fun v _ => h _
    have b : F x (u x) / K ≤ F x (w x) / K := div_le_div_of_nonneg_right (mono x (h x)) hK.le
    simp only [hT]; linarith
  have T0 : (0 : X → ℝ) ≤ T 0 := fun x => by simp only [hT, Pi.zero_apply, Finset.sum_const_zero, zero_add]; exact div_nonneg (div_nonneg (F0 x) hK.le) (by norm_num)
  have TG : T G ≤ G := fun x => by
    have := above x
    rw [spread_mean] at this
    have : F x (G x) / K ≤ 24 * G x - ∑ v ∈ ways, G (x + d v) := by rw [div_le_iff₀ hK]; nlinarith
    simp only [hT]; linarith
  have G0 : (0 : X → ℝ) ≤ G := hG
  haveI : Fact ((0 : X → ℝ) ≤ G) := ⟨G0⟩
  let Φ : Set.Icc (0 : X → ℝ) G →o Set.Icc (0 : X → ℝ) G := ⟨fun u => ⟨T u.1, T0.trans (Tm u.2.1), (Tm u.2.2).trans TG⟩, fun u w h => Tm h⟩
  refine ⟨(OrderHom.lfp Φ).1, fun x => ⟨(OrderHom.lfp Φ).2.1 x, (OrderHom.lfp Φ).2.2 x⟩, fun x => ?_⟩
  have e : T (OrderHom.lfp Φ).1 x = (OrderHom.lfp Φ).1 x := congrFun (congrArg Subtype.val Φ.map_lfp) x
  simp only [hT] at e
  rw [spread_mean]
  have : F x ((OrderHom.lfp Φ).1 x) = K * (F x ((OrderHom.lfp Φ).1 x) / K) := by field_simp
  rw [this, ← mul_neg]; congr 1; linarith

end Lattice

end RH.ThesisDirac
