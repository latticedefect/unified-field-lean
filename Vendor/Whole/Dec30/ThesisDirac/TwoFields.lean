import Vendor.Whole.Dec30.ThesisDirac.SpaceField

/-!
# Two fields can turn and one cannot

Tom, 2026-12-30, on the two numbers of the electron's field: "two feilds is like naviar stokes spin". Twenty-third file of the folder.

**Where it was.** Tom's chapter 12 §12.2.1a and `OPENAI_NAVIER_STOKES_THESIS_RELATION_2026-09-08.md` §15.14 have the equation of the vortex with the packing fields in it: the force `Σ ζ_a ∇Φ_a` on the fluid, and from it the new vorticity `Σ ∇ζ_a × ∇Φ_a`, which vanishes where the gradients are aligned. A flow `∇φ + a∇b` has the vorticity `∇a × ∇b` (Clebsch). The stretching of a vortex by a given velocity gradient, without that source, is in Lean in `RH.VortexJoins` (`VortexStretch.lean`).
New here: the source on the lattice, as an area, and what it says of the two numbers `a`, `b` of `SpaceField.lean`.

* **`gained`**: what `a db` gives from one site to another, `½(a + a')(b' − b)`, with the mean of `a` on the way. **`loop_is_area`**: round a closed way it adds up to the area that the way cuts out in the plane of the two numbers; `triangle_is_area` for three sites. (Areas of polygons as such are in the tree: `flatArea`, `qDoubledArea`.)
* **`no_spin_iff`**: it is zero round every three sites, whether hops join them or not, exactly if the points `(a, b)` of all sites lie on one straight line. **`one_number`**: then it is zero round every closed way. **`curve_gains`**: a curved `b = f(a)` gains round three sites; in smooth fields it does not, so this part is the lattice.
* **`push_is_area`**: chapter 12's force drives round a closed way what the way cuts out in the planes `(ζ_a, Φ_a)`. **`even_no_push`**, **`shares_no_push`**: nothing, if every `ζ_a` is one number over all sites, or if the fields are shares that add up to one number and all have the same `ζ` at a site, which is chapter 12's rest for the phases.
* **`one_load_no_spin`**: if both numbers are bounded and pulled back at one rate `l > 0`, and the same `μ` is taken off wherever there is matter, then `b = μa` and nothing turns.
* **`small_triangle`**, `area_is_vorticity`: for small triangles in smooth fields the area is the vorticity `∇a × ∇b` through the triangle. **`vortex_line`**: the direction `∇a × ∇b` is tangent to the surfaces on which `a`, `b` and so the bare mass `massPot (9a − b)` are constant.
* **`flux_is_area`**, **`one_number_unseen`**: put `a db` into the phases of the links. Round three sites they turn a wave by the area. If there is only one number, the operator with these links is the one without them, seen in another phase at every site: the electron does not feel it.

**What it teaches.** The number of fields decides what can turn. One number has slopes, two have an area. The electron's field has two, the strengths of its two loads, and they part for two reasons: what is taken off differs between places that hold matter, or the curvature answers the two at different rates. By computation the second is the stronger. And a turning of the two is what a phase on the links can carry and a single potential cannot: to the electron it would be a magnetic field, with the area as its flux.

**Triviality check.** `loop_is_area` is the area of a polygon, `push_is_area` the same with the sums exchanged, `one_load_no_spin` is `one_field` and linearity, `vortex_line` two lines of algebra. The content is where the electron's two numbers stand with it.
**Put in:** that `a db` is read as a flow, or as the phase of a link; `electron_and_space` has links 1. That both numbers are pulled back at one rate; `electron_and_space` has no pull back, and the computed answers at 197 lie between `0.07` and `1.65` and mix the two. No fluid is here: no velocity, no pressure, no viscosity, and `a` and `b` are not carried along by anything. This is the turning of a vortex, not the spin ½ of the electron.
**Computed, not in Lean**, for given matter that stands still, in lumps of width `1.6`, two of them 8 cells apart, `K = γ = 1`: the largest `|∇a × ∇b|` over the largest `|∇a||∇b|`, at the spacings 1, ½ and ¼. With both pulled back at `0.1` and the mass of the place taken off: one round lump `0.005, 0.001, 0.0003`, so nothing in the limit; two like lumps `0.005, 0.002, 0.002`; two unlike ones (3 to 0.6) `0.008, 0.005, 0.004`. With the pull backs `0.07` and `1.65` and one mass taken off everywhere two like lumps have `0.06` at the spacing ½.

What is not here: a flow; the size of the phase on the links; a vortex that ends in a whole number.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Filter Topology Matrix
attribute [-instance] Classical.decEq Classical.propDecidable

section Area

variable {X : Type*}

/-- What `a db` gives on the way from `x` to `y`. -/
def gained (a b : X → ℝ) (x y : X) : ℝ := (a x + a y) / 2 * (b y - b x)

/-- The area of the triangle of three sites in the plane of the two numbers, with its sense. -/
def cut (a b : X → ℝ) (x y z : X) : ℝ := ((a y - a x) * (b z - b x) - (a z - a x) * (b y - b x)) / 2

theorem triangle_is_area (a b : X → ℝ) (x y z : X) : gained a b x y + gained a b y z + gained a b z x = cut a b x y z := by unfold gained cut; ring

/-- **Round a closed way `a db` adds up to the area that the way cuts out in the plane of the two numbers.** -/
theorem loop_is_area (a b : X → ℝ) (p : ℕ → X) (n : ℕ) (hp : p n = p 0) : ∑ i ∈ Finset.range n, gained a b (p i) (p (i + 1)) = ∑ i ∈ Finset.range n, cut a b (p 0) (p i) (p (i + 1)) := by
  have t : ∀ i, gained a b (p i) (p (i + 1)) = cut a b (p 0) (p i) (p (i + 1)) + (gained a b (p 0) (p (i + 1)) - gained a b (p 0) (p i)) := fun i => by unfold gained cut; ring
  rw [Finset.sum_congr rfl fun i _ => t i, Finset.sum_add_distrib, Finset.sum_range_sub fun i => gained a b (p 0) (p i), hp]; simp

/-- **If the points `(a, b)` lie on one straight line there is nothing round any closed way.** -/
theorem one_number {a b : X → ℝ} {α β c : ℝ} (h0 : α ≠ 0 ∨ β ≠ 0) (h : ∀ x, α * a x + β * b x = c) (p : ℕ → X) (n : ℕ) (hp : p n = p 0) : ∑ i ∈ Finset.range n, gained a b (p i) (p (i + 1)) = 0 := by
  rw [loop_is_area a b p n hp]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e1 := h (p 0); have e2 := h (p i); have e3 := h (p (i + 1))
  unfold cut
  rcases h0 with h0 | h0
  · refine (mul_eq_zero.1 (?_ : α * _ = 0)).resolve_left h0; linear_combination (b (p (i + 1)) - b (p 0)) / 2 * (e2 - e1) - (b (p i) - b (p 0)) / 2 * (e3 - e1)
  · refine (mul_eq_zero.1 (?_ : β * _ = 0)).resolve_left h0; linear_combination (a (p i) - a (p 0)) / 2 * (e3 - e1) - (a (p (i + 1)) - a (p 0)) / 2 * (e2 - e1)

/-- **Round every three sites there is nothing exactly if the points `(a, b)` of all sites lie on one straight line.** The three sites need not be joined by hops. -/
theorem no_spin_iff [Nonempty X] (a b : X → ℝ) : (∀ x y z, gained a b x y + gained a b y z + gained a b z x = 0) ↔ ∃ α β c : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ x, α * a x + β * b x = c := by
  constructor
  · intro H
    obtain ⟨o⟩ := ‹Nonempty X›
    by_cases hs : ∀ x, a x = a o ∧ b x = b o
    · exact ⟨1, 0, a o, Or.inl one_ne_zero, fun x => by rw [(hs x).1]; ring⟩
    · obtain ⟨y, hy⟩ := not_forall.1 hs
      refine ⟨b y - b o, -(a y - a o), (b y - b o) * a o - (a y - a o) * b o, ?_, fun x => ?_⟩
      · by_contra hc
        obtain ⟨h1, h2⟩ := not_or.1 hc
        exact hy ⟨by linarith [not_not.1 h2], by linarith [not_not.1 h1]⟩
      · have := H o y x
        rw [triangle_is_area] at this; unfold cut at this; linarith
  · rintro ⟨α, β, c, h0, h⟩ x y z
    have := one_number h0 h (fun i => if i = 1 then y else if i = 2 then z else x) 3 rfl
    simpa [Finset.sum_range_succ] using this

/-- A curved `b = f(a)` gains on the lattice: `a = 0, 1, 2` and `b = a²` cut out the area 1. -/
theorem curve_gains : ∃ a b : Fin 3 → ℝ, (∀ x, b x = a x ^ 2) ∧ gained a b 0 1 + gained a b 1 2 + gained a b 2 0 = 1 :=
  ⟨fun x => (x.val : ℝ), fun x => (x.val : ℝ) ^ 2, fun _ => rfl, by norm_num [gained]⟩

/-! ## The push of chapter 12 -/

variable {k : Type*} [Fintype k]

/-- **What the fields drive round a closed way.** With the chemical potentials `ζ` of the fields `Φ` the force `Σ ζ ∇Φ` adds up, round a closed way, to the areas that the way cuts out in the planes `(ζ, Φ)`. -/
theorem push_is_area (ζ Φ : k → X → ℝ) (p : ℕ → X) (n : ℕ) (hp : p n = p 0) : ∑ i ∈ Finset.range n, ∑ r, gained (ζ r) (Φ r) (p i) (p (i + 1)) = ∑ r, ∑ i ∈ Finset.range n, cut (ζ r) (Φ r) (p 0) (p i) (p (i + 1)) := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => loop_is_area _ _ p n hp

/-- Where every potential is one number over all sites nothing is driven round. -/
theorem even_no_push (ζ Φ : k → X → ℝ) (c : k → ℝ) (h : ∀ r x, ζ r x = c r) (p : ℕ → X) (n : ℕ) (hp : p n = p 0) : ∑ i ∈ Finset.range n, ∑ r, gained (ζ r) (Φ r) (p i) (p (i + 1)) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun r _ => one_number (α := 1) (β := 0) (c := c r) (Or.inl one_ne_zero) (fun x => by rw [h]; ring) p n hp

/-- **Shares at rest drive nothing.** If the fields are shares that add up to one number at every site, and all have the same chemical potential there, the force gives nothing on any way. -/
theorem shares_no_push (ζ : X → ℝ) (Φ : k → X → ℝ) (c : ℝ) (h : ∀ x, ∑ r, Φ r x = c) (x y : X) : ∑ r, gained ζ (Φ r) x y = 0 := by
  simp only [gained, ← Finset.mul_sum, Finset.sum_sub_distrib, h]; ring

end Area

/-! ## The electron's two numbers -/

section Electron

/-- **With one load everywhere the two numbers are one.** Let the curvature answer both numbers with the same pull back `l > 0`, let both be bounded, and let `m x` be taken off at the site `x`, the same `μ` wherever there is matter `D`. Then `b = μa`, and there is nothing round any closed way. -/
theorem one_load_no_spin {K l γ μ M : ℝ} (hK : 0 < K) (hl : 0 < l) {D m a b : (Fin 4 → ℤ) → ℝ} (hm : ∀ x, D x ≠ 0 → m x = μ) (ha : ∀ x, K * spread here a x - l * a x = -(γ * D x)) (hb : ∀ x, K * spread here b x - l * b x = -(γ * (m x * D x))) (ba : ∀ x, |a x| ≤ M) (bb : ∀ x, |b x| ≤ M) :
    (∀ x, b x = μ * a x) ∧ ∀ (p : ℕ → Fin 4 → ℤ) (n : ℕ), p n = p 0 → ∑ i ∈ Finset.range n, gained a b (p i) (p (i + 1)) = 0 := by
  have same : ∀ x, m x * D x = μ * D x := fun x => by
    by_cases h0 : D x = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hm x h0]
  have e : b = fun x => μ * a x := one_field (d := here) (M := max M (|μ| * M)) hK hl (ρ := fun x => γ * (m x * D x)) hb
    (fun x => by rw [spread_mul, same]; linear_combination μ * ha x) (fun x => (bb x).trans (le_max_left _ _))
    fun x => by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (ba x) (abs_nonneg _)).trans (le_max_right _ _)
  exact ⟨fun x => congrFun e x, fun p n hp => one_number (α := μ) (β := -1) (c := 0) (Or.inr (by norm_num)) (fun x => by rw [congrFun e x]; ring) p n hp⟩

end Electron

/-! ## The two numbers in the phases of the links -/

section Links

/-- The phase that `a db` gives a link, with a strength `θ`. -/
def turnBy (θ : ℝ) {X : Type*} (a b : X → ℝ) (x y : X) : ℂ := Complex.exp ((θ * gained a b x y : ℝ) * Complex.I)

/-- **Round three sites the links turn a wave by the area.** -/
theorem flux_is_area (θ : ℝ) {X : Type*} (a b : X → ℝ) (x y z : X) : turnBy θ a b x y * turnBy θ a b y z * turnBy θ a b z x = Complex.exp ((θ * cut a b x y z : ℝ) * Complex.I) := by
  rw [turnBy, turnBy, turnBy, ← Complex.exp_add, ← Complex.exp_add, ← triangle_is_area]; congr 1; push_cast; ring

/-- If the points lie on one straight line, `a db` is the difference of one function. -/
theorem one_number_slope {X : Type*} {a b : X → ℝ} {α β c : ℝ} (h0 : α ≠ 0 ∨ β ≠ 0) (h : ∀ x, α * a x + β * b x = c) : ∃ g : X → ℝ, ∀ x y, gained a b x y = g y - g x := by
  by_cases hb : β = 0
  · have ha : α ≠ 0 := h0.resolve_right fun h => h hb
    have e : ∀ x, a x = c / α := fun x => by rw [eq_div_iff ha]; linarith [h x, show β * b x = 0 by rw [hb, zero_mul]]
    exact ⟨fun x => c / α * b x, fun x y => by rw [gained, e, e]; ring⟩
  · have e : ∀ x, b x = (c - α * a x) / β := fun x => by rw [eq_div_iff hb]; linarith [h x]
    exact ⟨fun x => -(α / β) * a x ^ 2 / 2, fun x y => by rw [gained, e, e]; field_simp; ring⟩

/-- Phases on the links that are the difference of one function are a change of the phase of the wave at every site. -/
theorem line_phase (m : (Fin 4 → ℤ) → ℂ) (g : (Fin 4 → ℤ) → ℝ) (ψ : (Fin 4 → ℤ) → Fin 4 → ℂ) (x : Fin 4 → ℤ) :
    lineWilson m (fun x v => Complex.exp ((g (x + v) - g x : ℝ) * Complex.I)) (fun y => Complex.exp ((-g y : ℝ) * Complex.I) • ψ y) x = Complex.exp ((-g x : ℝ) * Complex.I) • lineWilson m (fun _ _ => 1) ψ x := by
  have key : ∀ v, Complex.exp ((g (x + v) - g x : ℝ) * Complex.I) • (Complex.exp ((-g (x + v) : ℝ) * Complex.I) • ψ (x + v)) = Complex.exp ((-g x : ℝ) * Complex.I) • ψ (x + v) := fun v => by
    rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  have each : ∀ v, (3 : ℂ) • (Complex.exp ((-g x : ℝ) * Complex.I) • ψ x - Complex.exp ((g (x + v) - g x : ℝ) * Complex.I) • (Complex.exp ((-g (x + v) : ℝ) * Complex.I) • ψ (x + v))) +
      slash v *ᵥ (Complex.exp ((g (x + v) - g x : ℝ) * Complex.I) • (Complex.exp ((-g (x + v) : ℝ) * Complex.I) • ψ (x + v))) =
        Complex.exp ((-g x : ℝ) * Complex.I) • ((3 : ℂ) • (ψ x - (1 : ℂ) • ψ (x + v)) + slash v *ᵥ ((1 : ℂ) • ψ (x + v))) := fun v => by
    rw [key, Matrix.mulVec_smul, one_smul]; module
  rw [lineWilson, lineWilson, Finset.sum_congr rfl fun v _ => each v, ← Finset.smul_sum]; module

/-- **One number on the links is not felt.** If the points `(a, b)` of all sites lie on one straight line, the operator with the phases of `a db` on its links is, but for a phase of the wave at every site, the operator without them. -/
theorem one_number_unseen (θ : ℝ) {a b : (Fin 4 → ℤ) → ℝ} {α β c : ℝ} (h0 : α ≠ 0 ∨ β ≠ 0) (h : ∀ x, α * a x + β * b x = c) (m : (Fin 4 → ℤ) → ℂ) :
    ∃ g : (Fin 4 → ℤ) → ℝ, ∀ (ψ : (Fin 4 → ℤ) → Fin 4 → ℂ) x, lineWilson m (fun x v => turnBy θ a b x (x + v)) (fun y => Complex.exp ((-g y : ℝ) * Complex.I) • ψ y) x = Complex.exp ((-g x : ℝ) * Complex.I) • lineWilson m (fun _ _ => 1) ψ x := by
  obtain ⟨g, hg⟩ := one_number_slope h0 h
  refine ⟨fun x => θ * g x, fun ψ x => ?_⟩
  rw [← line_phase m (fun x => θ * g x) ψ x]
  congr 1; funext x v; rw [turnBy, hg]; congr 3; ring

end Links

/-! ## In smooth fields it is the vorticity -/

section Smooth

/-- **For small triangles the area is the vorticity through the triangle.** -/
theorem small_triangle {a b : (Fin 3 → ℝ) → ℝ} {a' b' : (Fin 3 → ℝ) →L[ℝ] ℝ} {x : Fin 3 → ℝ} (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) (u v : Fin 3 → ℝ) :
    Tendsto (fun ε : ℝ => (gained a b x (x + ε • u) + gained a b (x + ε • u) (x + ε • v) + gained a b (x + ε • v) x) / ε ^ 2) (𝓝[≠] 0) (𝓝 ((a' u * b' v - a' v * b' u) / 2)) := by
  have s : ∀ {f : (Fin 3 → ℝ) → ℝ} {f' : (Fin 3 → ℝ) →L[ℝ] ℝ}, HasFDerivAt f f' x → ∀ w, Tendsto (fun ε : ℝ => ε⁻¹ * (f (x + ε • w) - f x)) (𝓝[≠] 0) (𝓝 (f' w)) := fun {f f'} hf w => by
    simpa only [smul_eq_mul] using hasLineDerivAt_iff_tendsto_slope_zero.1 (hf.hasLineDerivAt w)
  refine ((((s ha u).mul (s hb v)).sub ((s ha v).mul (s hb u))).div_const 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h0 : ε ≠ 0 := hε
  rw [triangle_is_area, cut]; field_simp

/-- The same with the gradients: `½ (∇a × ∇b) · (u × v)`. -/
theorem area_is_vorticity (g h u v : Fin 3 → ℝ) : (g ⬝ᵥ u * (h ⬝ᵥ v) - g ⬝ᵥ v * (h ⬝ᵥ u)) / 2 = (crossProduct g h ⬝ᵥ crossProduct u v) / 2 := by
  rw [cross_dot_cross]

/-- **The direction of the vorticity is tangent to the surfaces of constant `a`, `b` and `9a − b`**, on which the bare mass depends; and `a∇b` alone has no part along its own vorticity. -/
theorem vortex_line (g h : Fin 3 → ℝ) (t : ℝ) : crossProduct g h ⬝ᵥ g = 0 ∧ crossProduct g h ⬝ᵥ h = 0 ∧ crossProduct g h ⬝ᵥ ((9 : ℝ) • g - h) = 0 ∧ crossProduct g h ⬝ᵥ (t • h) = 0 := by
  have a : crossProduct g h ⬝ᵥ g = 0 := by rw [dotProduct_comm]; exact dot_self_cross g h
  have b : crossProduct g h ⬝ᵥ h = 0 := by rw [dotProduct_comm]; exact dot_cross_self g h
  refine ⟨a, b, ?_, ?_⟩
  · rw [dotProduct_sub, dotProduct_smul, a, b]; simp
  · rw [dotProduct_smul, b]; simp

end Smooth

end RH.ThesisDirac
