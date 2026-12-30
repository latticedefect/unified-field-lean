import Vendor.Whole.Dec30.ThesisDirac.CarriedLine

/-!
# What curves a site: one action for the curvature, the entropy and the matter, and the equation it gives

Tom, 2026-12-30: "What curves a site / I look in your notes and the tree for an equation for the step at each site". Eighteenth file of the folder. `CarriedLine.lean` takes the network of every site as given.

**Where it was.** Both halves are Tom's. The curvature: `CHEMICAL_POTENTIAL_RICCI_RELATIONSHIP_2026-09-06.md` §2, one step of the Ricci flow is the least of a cost and a relative entropy; in Lean `RH.ChemicalPotential.stepAction`, `lawStep_unique_min`, `lawStep_fixed_iff`. At rest a network has one curvature on all its roads, the vacuum equation (chapter 4 §4.6.7, Lemma A and Theorem H); chapter 11 §11.6.8d leaves the one with sources open.
The matter: `12_cosmology_gravity/review_checks_2026-10-02/involution_ricci_matter_source_audit.md` takes for the source on a road the derivative of a wave's energy by the logarithm of the road's weight, writes the law `ẇ = w(R + γω²S)`, both parts measured from their means, and asks for its coupling "from a common action". `review_checks_2026-10-03/q7_channel_gradient_flow_diagram_choice_audit.md` has two such sources, from an energy linear
and from one quadratic in the weights, solves the linear one by exponentials, and finds that descent does not choose between them. Chapter 12 §12.2.1a proposes a strength, `(25/27) φ^{−2n}`, for the source of the `q = 7` channel. New here: the two in one action, its least, and which source the one operator has.

* **`siteAction`**: the tree's action and an energy of the matter, linear in the weights. **`site_equation`**: its least, and the only one, is `siteLaw`: every road times `(1 − hκ) e^{−hm}`, divided by the sum. `joined`, `joined_tendsto`: this is a step with the curvature `κ + m`, for small `h`.
* **`site_flow`**: it starts with `ẇ = w(mean of (κ + m) − (κ + m))`: the form of the law of 2 October, with the linear source of 3 October. So the flow stands still at its start exactly if `κ + m` is one number on all roads in use (**`site_still`**); a step of a fixed size rests exactly if `(1 − hκ) e^{−hm}` is (**`site_balance`**).
* **`shell_is_linear`**: the energy of the network's Wilson term, `own` of `OneWilson.lean`, less `μ` times the square of the field, is a sum over the roads, each with its weight and the `load μ` of the field on it, for every `μ`; `own_is_linear` is `μ = 0`. So the matter of the one operator is a matter term of this action, up to the `½` and the total weight, by which the law of the roads is divided. **`rest_sign`**: for a field with `γ⁰u = −u`, as the solution at rest that shrinks in time has, its minus sign there turns into the plus sign here, with `ψ̄ = ψ†γ⁰`.
* **`light_no_load`**: light loads no road. **`load_total`**: the loads of a wave of mass `μ`, summed with the weights, are `2μ` times its square (each road counted both ways); with `μ` taken off at both ends they add up to nothing.
* `weighed`, **`weighed_is_step`**: the network with every road multiplied, and that the law of its roads is `siteLaw`, so for `h > 0` the least of the action.
* **`matter_attracts`**: let any wave load its own network, with its mass taken off, the plus sign and any strength. There the same wave has less energy for its square than its mass was, unless it loads no road.

**What it teaches.** The step of a site is set by the curvature of its own network and by the matter there. Sites that start from one network have one curvature, so what first makes them differ is the matter; after that their curvatures differ too. The source on a road is how much the field differs along it, less its mass times how much of it there is at the two ends. For light both are zero, so it curves nothing.
Of the two energies of 3 October the one operator has the linear one, because its own is linear in the roads; the quadratic one has a common action with the Ricci step too (not in Lean). And with the plus sign and its mass taken off, what matter does to a site makes the site cheaper for the same wave.

**Triviality check.** `site_equation` is `lawStep_unique_min` with `e^{−hm}` taken into the curvature. `matter_attracts` is `x e^{−tx} ≤ x`, summed over the roads where the loads add up to nothing.
**Put in:** the plus sign, except for a field at rest that shrinks in time (the one that grows has `γ⁰u = u` and keeps the minus sign); the mass taken off, for the reason that on a solution the motion acts on a wave as its mass, so the operator leaves `load μ`; the strength, one number for the ratio of the two units, which stands inside `m`; the size `h` of the step and the network `p` from which it is measured.
**Every site answers for itself.** The action has no cost for two neighbouring networks to differ. So the curvature sits where the matter is and does not reach further: this is no Newtonian field. That it is gravity is a reading, and not the one of Einstein's equation with a scalar field: there the curvature along a road grows with the difference of the field, here at rest `κ = Λ − m`, so for the same squares at the two ends it falls with it.
**Tested outside Lean:** the least against 1,200 other laws, with the curvatures of 197; `matter_attracts` for all 1,512 waves of 200 random networks. Without the mass taken off it is not always so (a chain of four with the weights 1, 3, 1).

What is not here: a cost between neighbouring sites; the size of the strength; the sign for any other field.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.ChemicalPotential
open RH.Thesis.RicciFlow (flowStep)
open YangMills (Walk)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## One action for the curvature, the entropy and the matter -/

section Action

variable {E : Type*} [Fintype E] {h : ℝ} {κ m p : E → ℝ}

/-- **The action of a site**: the tree's action of a Ricci step, the cost of the curvature and the relative entropy to the law `p` over `h`, and the energy of the matter there, which is linear in the weights of the roads, `m e` for the road `e`. -/
def siteAction (h : ℝ) (κ m p x : E → ℝ) : ℝ := stepAction h κ p x + ∑ e, m e * x e

/-- **The step of a site**: every road is multiplied by `(1 − hκ) e^{−hm}`, and all are divided by their sum. -/
def siteLaw (h : ℝ) (κ m p : E → ℝ) (e : E) : ℝ := (1 - h * κ e) * Real.exp (-(h * m e)) * p e / ∑ f, (1 - h * κ f) * Real.exp (-(h * m f)) * p f

/-- Curvature and matter in one: the curvature that makes the same step alone. -/
def joined (h : ℝ) (κ m : E → ℝ) (e : E) : ℝ := (1 - (1 - h * κ e) * Real.exp (-(h * m e))) / h

omit [Fintype E] in
theorem joined_step (hh : h ≠ 0) (e : E) : 1 - h * joined h κ m e = (1 - h * κ e) * Real.exp (-(h * m e)) := by
  rw [joined, mul_div_cancel₀ _ hh]; ring

omit [Fintype E] in
theorem joined_pos (hh : h ≠ 0) (hk : ∀ e, 0 < 1 - h * κ e) (e : E) : 0 < 1 - h * joined h κ m e := by
  rw [joined_step hh]; exact mul_pos (hk e) (Real.exp_pos _)

omit [Fintype E] in
theorem joined_cost (hh : h ≠ 0) (hk : ∀ e, 0 < 1 - h * κ e) (e : E) : stepCost h (joined h κ m e) = stepCost h (κ e) + m e := by
  rw [stepCost, joined_step hh, Real.log_mul (hk e).ne' (Real.exp_pos _).ne', Real.log_exp, stepCost]; field_simp; ring

theorem siteAction_joined (hh : h ≠ 0) (hk : ∀ e, 0 < 1 - h * κ e) (x : E → ℝ) : siteAction h κ m p x = stepAction h (joined h κ m) p x := by
  have e : ∀ e, stepCost h (joined h κ m e) * x e = stepCost h (κ e) * x e + m e * x e := fun e => by rw [joined_cost hh hk e, add_mul]
  simp only [siteAction, stepAction, e, Finset.sum_add_distrib]; ring

theorem siteLaw_joined (hh : h ≠ 0) : siteLaw h κ m p = lawStep h (joined h κ m) p := funext fun e => by
  have s : ∀ f, flowStep h (joined h κ m f) (p f) = (1 - h * κ f) * Real.exp (-(h * m f)) * p f := fun f => by
    show (1 - h * joined h κ m f) * p f = _; rw [joined_step hh]
  rw [siteLaw, lawStep, s, Finset.sum_congr rfl fun f _ => s f]

/-- **The equation of a site.** The step with curvature and matter is a law on the roads of `p`, no other such law has a smaller action, and a law with the same action is this step. -/
theorem site_equation (hh : 0 < h) (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    IsLaw p (siteLaw h κ m p) ∧ ∀ x, IsLaw p x → siteAction h κ m p (siteLaw h κ m p) ≤ siteAction h κ m p x ∧ (siteAction h κ m p x = siteAction h κ m p (siteLaw h κ m p) ↔ x = siteLaw h κ m p) := by
  have := lawStep_unique_min (κ := joined h κ m) hh (joined_pos hh.ne' hk) hp hs
  simpa only [siteAction_joined hh.ne' hk, siteLaw_joined hh.ne'] using this

/-- **At rest curvature and matter balance on every road**: a site keeps its law exactly if `(1 − hκ) e^{−hm}` is one number on all its roads. -/
theorem site_balance (hh : h ≠ 0) (hk : ∀ e, 0 < 1 - h * κ e) (hp : ∀ e, 0 ≤ p e) (hs : ∑ e, p e = 1) :
    siteLaw h κ m p = p ↔ ∃ Λ : ℝ, ∀ e, p e ≠ 0 → (1 - h * κ e) * Real.exp (-(h * m e)) = Λ := by
  rw [siteLaw_joined hh, lawStep_fixed_iff hh (joined_pos hh hk) hp hs]
  constructor
  · intro H
    exact ⟨1 - h * ∑ f, joined h κ m f * p f, fun e he => by rw [← joined_step hh, H e he]⟩
  · rintro ⟨Λ, H⟩ e he
    have j : ∀ f, joined h κ m f * p f = (1 - Λ) / h * p f := fun f => by
      by_cases hf : p f = 0
      · rw [hf, mul_zero, mul_zero]
      · rw [joined, H f hf]
    rw [Finset.sum_congr rfl fun f _ => j f, ← Finset.mul_sum, hs, mul_one, joined, H e he]

omit [Fintype E] in
open Filter Topology in
/-- **For small steps it is the sum**: curvature plus matter. So for small `h` the step of the site is a step with the curvature `κ + m`. -/
theorem joined_tendsto (e : E) : Tendsto (fun h => joined h κ m e) (𝓝[≠] 0) (𝓝 (κ e + m e)) := by
  have d : HasDerivAt (fun h : ℝ => 1 - (1 - h * κ e) * Real.exp (-(h * m e))) (κ e + m e) 0 := by
    have a : HasDerivAt (fun h : ℝ => 1 - h * κ e) (-κ e) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (κ e)).const_sub 1
    have b : HasDerivAt (fun h : ℝ => Real.exp (-(h * m e))) (-m e) 0 := by simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (m e)).neg).exp
    refine ((a.mul b).const_sub 1).congr_deriv ?_
    simp; ring
  refine (hasDerivAt_iff_tendsto_slope.1 d).congr fun h => ?_
  rw [slope_def_field, joined]; simp

/-- **The start of the flow with matter**: `ẇ = w (mean of (κ + m) − (κ + m))`. The form is that of the sourced law in Tom's audit of 2 October; the source, with no weight of the road in it, is the linear one of his audit of 3 October. -/
theorem site_flow (hs : ∑ e, p e = 1) (e : E) : HasDerivAt (fun h => siteLaw h κ m p e) (p e * (∑ f, (κ f + m f) * p f - (κ e + m e))) 0 := by
  have d : ∀ f, HasDerivAt (fun h : ℝ => (1 - h * κ f) * Real.exp (-(h * m f)) * p f) (-((κ f + m f) * p f)) 0 := fun f => by
    have a : HasDerivAt (fun h : ℝ => 1 - h * κ f) (-κ f) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (κ f)).const_sub 1
    have b : HasDerivAt (fun h : ℝ => Real.exp (-(h * m f))) (-m f) 0 := by simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (m f)).neg).exp
    refine ((a.mul b).mul_const (p f)).congr_deriv ?_
    simp; ring
  have S := HasDerivAt.fun_sum (u := Finset.univ) fun f _ => d f
  have z : ∑ f, (1 - (0 : ℝ) * κ f) * Real.exp (-(0 * m f)) * p f = 1 := by simpa using hs
  refine ((d e).div S (by rw [z]; norm_num)).congr_deriv ?_
  rw [z, Finset.sum_neg_distrib]; simp; ring

/-- **When the flow stands still at its start**: exactly if curvature plus matter is one number on all roads in use. -/
theorem site_still (hs : ∑ e, p e = 1) : (∀ e, p e * (∑ f, (κ f + m f) * p f - (κ e + m e)) = 0) ↔ ∃ Λ : ℝ, ∀ e, p e ≠ 0 → κ e + m e = Λ := by
  constructor
  · intro H
    exact ⟨∑ f, (κ f + m f) * p f, fun e he => by linarith [(mul_eq_zero.1 (H e)).resolve_left he]⟩
  · rintro ⟨Λ, H⟩ e
    by_cases he : p e = 0
    · rw [he, zero_mul]
    · have j : ∀ f, (κ f + m f) * p f = Λ * p f := fun f => by
        by_cases hf : p f = 0
        · rw [hf, mul_zero, mul_zero]
        · rw [H f hf]
      rw [Finset.sum_congr rfl fun f _ => j f, ← Finset.mul_sum, hs, mul_one, H e he, sub_self, mul_zero]

end Action

/-! ## The matter of the one operator is linear in the roads -/

section Matter

variable {ι : Type*} [Fintype ι]

/-- What a field pulls on the road from `i` to `j`: three times the square of its difference there, less `μ` times its squares at the two ends. With `μ = 0`, half its sum over the roads with their weights is the energy of Wilson's term of the network (`own_is_linear`); with `μ` the mass of the wave, it is what is left of that when the wave moves. -/
def load (μ : ℝ) (u : Matrix (Fin 4) ι ℂ) (i j : ι) : ℝ := ∑ s, (3 * ‖u s i - u s j‖ ^ 2 - μ * (‖u s i‖ ^ 2 + ‖u s j‖ ^ 2))

theorem load_symm (μ : ℝ) (u : Matrix (Fin 4) ι ℂ) (i j : ι) : load μ u i j = load μ u j i :=
  Finset.sum_congr rfl fun s _ => by rw [norm_sub_rev]; ring

/-- **The energy of Wilson's term of the network is a sum over its roads, each with its weight**: so it is a matter term of `siteAction`, up to the `½` and the total weight. -/
theorem own_is_linear (w : Walk ι) (u : Matrix (Fin 4) ι ℂ) : onNet w u (own w u) = ((1 / 2 * ∑ i, ∑ j, w.π i * w.P i j * load 0 u i j : ℝ) : ℂ) := by
  have b : ∀ i j, (w.π i : ℂ) * w.P i j = w.π j * w.P j i := fun i j => by exact_mod_cast w.balance i j
  have one : onNet w u (own w u) = ∑ s, ∑ i, ∑ j, 3 * ((w.π i : ℂ) * w.P i j * (star (u s i) * (u s i - u s j))) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
    rw [own, Matrix.of_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have two : onNet w u (own w u) = ∑ s, ∑ i, ∑ j, 3 * ((w.π i : ℂ) * w.P i j * (star (u s j) * (u s j - u s i))) := by
    rw [one]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [b]
  have t : 2 * onNet w u (own w u) = ((∑ i, ∑ j, w.π i * w.P i j * load 0 u i j : ℝ) : ℂ) := by
    rw [two_mul]; nth_rw 1 [one]; rw [two, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [load]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have n : ((‖u s i - u s j‖ : ℝ) : ℂ) ^ 2 = star (u s i - u s j) * (u s i - u s j) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [n, star_sub]; push_cast; ring
  rw [Complex.ofReal_mul, ← t]; push_cast; ring

/-- **The same with the mass taken off**, for every `μ`: the energy of the network's term less `μ` times the square of the field is a sum over the roads with their weights, and `load μ` is what stands on each. This holds for every field. The reason to take `μ` off is that on a solution the motion acts on a wave of the network as its mass, so with `μ` the mass this is, up to the sign in front, all that the operator has of the network. -/
theorem shell_is_linear (w : Walk ι) (μ : ℝ) (u : Matrix (Fin 4) ι ℂ) : onNet w u (own w u) - μ * onNet w u u = ((1 / 2 * ∑ i, ∑ j, w.π i * w.P i j * load μ u i j : ℝ) : ℂ) := by
  have a : ∀ s, ∑ i, ∑ j, w.π i * w.P i j * ‖u s i‖ ^ 2 = ∑ i, w.π i * ‖u s i‖ ^ 2 := fun s => Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, w.ward, mul_one]
  have b : ∀ s, ∑ i, ∑ j, w.π i * w.P i j * ‖u s j‖ ^ 2 = ∑ i, w.π i * ‖u s i‖ ^ 2 := fun s => by
    rw [Finset.sum_comm, ← a]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [w.balance]
  have n : ∑ i, ∑ j, w.π i * w.P i j * ∑ s, (‖u s i‖ ^ 2 + ‖u s j‖ ^ 2) = 2 * ∑ s, ∑ i, w.π i * ‖u s i‖ ^ 2 := by
    have : ∀ i j, w.π i * w.P i j * ∑ s, (‖u s i‖ ^ 2 + ‖u s j‖ ^ 2) = ∑ s, (w.π i * w.P i j * ‖u s i‖ ^ 2 + w.π i * w.P i j * ‖u s j‖ ^ 2) := fun i j => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    simp only [this]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    simp only [Finset.sum_add_distrib, a, b]; ring
  have l : ∀ i j, w.π i * w.P i j * load μ u i j = w.π i * w.P i j * load 0 u i j - μ * (w.π i * w.P i j * ∑ s, (‖u s i‖ ^ 2 + ‖u s j‖ ^ 2)) := fun i j => by
    have : load μ u i j = load 0 u i j - μ * ∑ s, (‖u s i‖ ^ 2 + ‖u s j‖ ^ 2) := by
      rw [load, load, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [this]; ring
  rw [own_is_linear, onNet_self]
  simp only [l, Finset.sum_sub_distrib, ← Finset.mul_sum, n]
  push_cast; ring

/-- **Where the plus sign comes from.** In the one operator the network's term stands with a minus sign. On the solution at rest that shrinks in time `γ⁰` is `−1` (`electron_at_rest`), so with `ψ̄ = ψ†γ⁰` that term is the energy with a plus sign. On the one that grows `γ⁰` is `1` and the minus sign stays. -/
theorem rest_sign (w : Walk ι) {u : Matrix (Fin 4) ι ℂ} (hu : RH.QuarkPair.eg 0 * u = -u) : -onNet w (RH.QuarkPair.eg 0 * u) (own w u) = onNet w u (own w u) := by
  rw [hu]; simp [onNet]

/-- **Light pulls on nothing**; its mass is 0, so nothing is taken off. -/
theorem light_no_load (χ : Fin 4 → ℂ) (i j : ι) : load 0 (Matrix.vecMulVec χ fun _ : ι => (1 : ℂ)) i j = 0 := by
  simp [load, Matrix.vecMulVec_apply]

/-- **The whole pull is the mass.** For a wave `f` of the value `3 − μ`, the pull with `μ = 0`, summed over the roads with their weights, is `2μ` times the square of the wave; with the mass taken off it is zero. -/
theorem load_total (w : Walk ι) {f : ι → ℝ} {μ : ℝ} (hf : ∀ i, 3 * ∑ j, w.P i j * f j = (3 - μ) * f i) :
    ∑ i, ∑ j, w.π i * w.P i j * (3 * (f i - f j) ^ 2) = 2 * μ * ∑ i, w.π i * f i ^ 2 ∧ ∑ i, ∑ j, w.π i * w.P i j * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) = 0 := by
  have a : ∑ i, ∑ j, w.π i * w.P i j * f i ^ 2 = ∑ i, w.π i * f i ^ 2 := Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, w.ward, mul_one]
  have b : ∑ i, ∑ j, w.π i * w.P i j * f j ^ 2 = ∑ i, w.π i * f i ^ 2 := by
    rw [Finset.sum_comm, ← a]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [w.balance]
  have q := square_form w f (σ := 1) (by norm_num)
  simp only [one_mul] at q
  have e : ∑ i, w.π i * (f i * (f i - ∑ j, w.P i j * f j)) = μ / 3 * ∑ i, w.π i * f i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by linear_combination (-(1 / 3) * w.π i * f i) * hf i
  have first : ∑ i, ∑ j, w.π i * w.P i j * (3 * (f i - f j) ^ 2) = 2 * μ * ∑ i, w.π i * f i ^ 2 := by
    have : ∑ i, ∑ j, w.π i * w.P i j * (3 * (f i - f j) ^ 2) = 3 * ∑ i, ∑ j, w.π i * w.P i j * (f i - f j) ^ 2 := by
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, ← q, e]; ring
  refine ⟨first, ?_⟩
  have : ∀ i j, w.π i * w.P i j * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) = w.π i * w.P i j * (3 * (f i - f j) ^ 2) - μ * (w.π i * w.P i j * f i ^ 2 + w.π i * w.P i j * f j ^ 2) := fun i j => by ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, first, a, b]; ring

/-- A network with every road multiplied by a weight that is the same both ways. -/
def weighed (w : Walk ι) (g : ι → ι → ℝ) (hg : ∀ i j, 0 < g i j) (hs : ∀ i j, g i j = g j i) : Walk ι :=
  have pos : ∀ i, 0 < ∑ j, w.P i j * g i j := fun i => by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_nonneg (w.P_nonneg i j) (hg i j).le) fun h => ?_
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (w.P_nonneg i j) (hg i j).le).1 h.symm
    have : ∑ j, w.P i j = 0 := Finset.sum_eq_zero fun j hj => (mul_eq_zero.1 (z j hj)).resolve_right (hg i j).ne'
    rw [w.ward] at this; exact one_ne_zero this
  { π := fun i => w.π i * ∑ j, w.P i j * g i j
    P := fun i j => w.P i j * g i j / ∑ k, w.P i k * g i k
    π_pos := fun i => mul_pos (w.π_pos i) (pos i)
    P_nonneg := fun i j => div_nonneg (mul_nonneg (w.P_nonneg i j) (hg i j).le) (pos i).le
    ward := fun i => by rw [← Finset.sum_div, div_self (pos i).ne']
    balance := fun i j => by
      rw [mul_assoc, mul_div_cancel₀ _ (pos i).ne', mul_assoc, mul_div_cancel₀ _ (pos j).ne', ← mul_assoc, ← mul_assoc, w.balance, hs] }

/-- Its roads are the old ones, each multiplied by its weight. -/
theorem weighed_road (w : Walk ι) (g : ι → ι → ℝ) (hg : ∀ i j, 0 < g i j) (hs : ∀ i j, g i j = g j i) (i j : ι) : (weighed w g hg hs).π i * (weighed w g hg hs).P i j = w.π i * w.P i j * g i j := by
  have p : (∑ k, w.P i k * g i k) ≠ 0 := by
    intro h0
    have := (weighed w g hg hs).π_pos i
    rw [show (weighed w g hg hs).π i = w.π i * ∑ j, w.P i j * g i j from rfl, h0, mul_zero] at this
    exact lt_irrefl _ this
  show w.π i * (∑ j, w.P i j * g i j) * (w.P i j * g i j / ∑ k, w.P i k * g i k) = _
  field_simp

/-- **The network of the site equation.** If every road is multiplied by `(1 − hκ) e^{−hm}`, the law of the roads of the new network is the step of the site from the law of the old one: for `h > 0` the least of the action, by `site_equation`. -/
theorem weighed_is_step (w : Walk ι) {h : ℝ} (κ m : ι × ι → ℝ) (g : ι → ι → ℝ) (hg : ∀ i j, 0 < g i j) (hs : ∀ i j, g i j = g j i) (e : ∀ i j, g i j = (1 - h * κ (i, j)) * Real.exp (-(h * m (i, j)))) :
    edgeLaw (weighed w g hg hs) = siteLaw h κ m (edgeLaw w) := funext fun x => by
  have ne : Nonempty ι := ⟨x.1⟩
  have hc : ∀ f : ι × ι, (weighed w g hg hs).c f.1 f.2 = w.c f.1 f.2 * g f.1 f.2 := fun f => weighed_road w g hg hs f.1 f.2
  have S : ∑ f : ι × ι, w.c f.1 f.2 ≠ 0 := by rw [sum_c]; exact (Finset.sum_pos (fun i _ => w.π_pos i) Finset.univ_nonempty).ne'
  have t : ∀ f : ι × ι, (1 - h * κ f) * Real.exp (-(h * m f)) * edgeLaw w f = w.c f.1 f.2 * g f.1 f.2 / ∑ f : ι × ι, w.c f.1 f.2 := fun f => by
    rw [edgeLaw, ← e f.1 f.2]; ring
  rw [siteLaw, t, Finset.sum_congr rfl fun f _ => t f, ← Finset.sum_div, div_div_div_cancel_right₀ S, edgeLaw, hc, Finset.sum_congr rfl fun f _ => hc f]

/-- **Matter attracts**, with its mass taken off and the plus sign. Let a wave `f` of mass `μ` pull on its own network with any strength `t > 0`. On the new network the same wave has less energy than `μ` for its square, unless it pulls on no road at all. -/
theorem matter_attracts (w : Walk ι) {f : ι → ℝ} {μ : ℝ} (hf : ∀ i, 3 * ∑ j, w.P i j * f j = (3 - μ) * f i) {t : ℝ} (ht : 0 < t) (g : ι → ι → ℝ) (hg : ∀ i j, 0 < g i j) (hs : ∀ i j, g i j = g j i)
    (e : ∀ i j, g i j = Real.exp (-(t * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2))))) (hne : ∃ i j, 0 < w.P i j ∧ 3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2) ≠ 0) :
    ∑ i, (weighed w g hg hs).π i * (f i * (3 * f i - 3 * ∑ j, (weighed w g hg hs).P i j * f j)) < μ * ∑ i, (weighed w g hg hs).π i * f i ^ 2 := by
  set W := weighed w g hg hs with hW
  have road : ∀ i j, W.π i * W.P i j = w.π i * w.P i j * g i j := weighed_road w g hg hs
  have a : ∑ i, ∑ j, W.π i * W.P i j * f i ^ 2 = ∑ i, W.π i * f i ^ 2 := Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, W.ward, mul_one]
  have b : ∑ i, ∑ j, W.π i * W.P i j * f j ^ 2 = ∑ i, W.π i * f i ^ 2 := by
    rw [Finset.sum_comm, ← a]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [W.balance]
  have q := square_form W f (σ := 1) (by norm_num)
  simp only [one_mul] at q
  -- twice the difference is the pull on the new roads
  have new : 2 * (∑ i, W.π i * (f i * (3 * f i - 3 * ∑ j, W.P i j * f j)) - μ * ∑ i, W.π i * f i ^ 2) = ∑ i, ∑ j, W.π i * W.P i j * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) := by
    have l : ∀ i j, W.π i * W.P i j * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) = 3 * (W.π i * W.P i j * (f i - f j) ^ 2) - μ * (W.π i * W.P i j * f i ^ 2 + W.π i * W.P i j * f j ^ 2) := fun i j => by ring
    have k : ∑ i, W.π i * (f i * (3 * f i - 3 * ∑ j, W.P i j * f j)) = 3 * ∑ i, W.π i * (f i * (f i - ∑ j, W.P i j * f j)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [l, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, a, b, ← q]
    rw [k]; ring
  have old := (load_total w hf).2
  have le : ∀ i j, W.π i * W.P i j * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) ≤ w.π i * w.P i j * (3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)) := fun i j => by
    rw [road, e]
    set y := 3 * (f i - f j) ^ 2 - μ * (f i ^ 2 + f j ^ 2)
    have p : 0 ≤ w.π i * w.P i j := mul_nonneg (w.π_pos i).le (w.P_nonneg i j)
    have : Real.exp (-(t * y)) * y ≤ y := by
      rcases le_or_gt 0 y with hy | hy
      · have : Real.exp (-(t * y)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg ht.le hy; linarith)
        nlinarith
      · have : 1 ≤ Real.exp (-(t * y)) := Real.one_le_exp (by have := mul_neg_of_pos_of_neg ht hy; linarith)
        nlinarith
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this p
  obtain ⟨i₀, j₀, hP, hy⟩ := hne
  have lt : W.π i₀ * W.P i₀ j₀ * (3 * (f i₀ - f j₀) ^ 2 - μ * (f i₀ ^ 2 + f j₀ ^ 2)) < w.π i₀ * w.P i₀ j₀ * (3 * (f i₀ - f j₀) ^ 2 - μ * (f i₀ ^ 2 + f j₀ ^ 2)) := by
    rw [road, e]
    set y := 3 * (f i₀ - f j₀) ^ 2 - μ * (f i₀ ^ 2 + f j₀ ^ 2)
    have p : 0 < w.π i₀ * w.P i₀ j₀ := mul_pos (w.π_pos i₀) hP
    have : Real.exp (-(t * y)) * y < y := by
      rcases lt_or_gt_of_ne hy with hy | hy
      · have : 1 < Real.exp (-(t * y)) := Real.one_lt_exp_iff.2 (by have := mul_neg_of_pos_of_neg ht hy; linarith)
        nlinarith
      · have : Real.exp (-(t * y)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by have := mul_pos ht hy; linarith)
        nlinarith
    rw [mul_assoc]; exact mul_lt_mul_of_pos_left this p
  have total := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum fun j _ => le i j) ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => le i₀ j) ⟨j₀, Finset.mem_univ _, lt⟩⟩
  rw [← new, old] at total
  linarith

end Matter

end RH.ThesisDirac
