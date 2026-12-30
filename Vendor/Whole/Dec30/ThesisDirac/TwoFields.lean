import Vendor.Whole.Dec30.ThesisDirac.SpaceField

/-!
# Two fields make a vortex and one cannot

Tom, 2026-12-30, on the two numbers of the electron's field: "two feilds is like naviar stokes spin". Twenty-third file of the folder.

**Where it was.** Tom's chapter 12 §12.2.1a and `OPENAI_NAVIER_STOKES_THESIS_RELATION_2026-09-08.md` §15.14 have the equation of the vortex with the packing fields in it: the force `Σ ζ_a ∇Φ_a` on the fluid, and from it the new vorticity `Σ ∇ζ_a × ∇Φ_a`, which "vanishes … for locally aligned gradients". A flow `a∇b` has the vorticity `∇a × ∇b` (Clebsch, 1857). What a vortex does once it is there, the stretching, is in Lean in `RH.VortexJoins` (`VortexStretch.lean`) and `RH.HoleStretch`.
New here: the same on the lattice, exactly, and what it says of the two numbers `a`, `b` of `SpaceField.lean`.

* **`gained`**: what `a db` gives on the way from one site to another, `½(a + a')(b' − b)`. **`loop_is_area`**: round a closed way it adds up to the area that the way cuts out in the plane of the two numbers; `triangle_is_area` for three sites.
* **`no_spin_iff`**: it is zero round every three sites exactly if the two numbers of all sites lie on one line, that is if there is only one number. **`one_number`**: then it is zero round every closed way.
* **`push_is_area`**: chapter 12's force `Σ ζ_a ∇Φ_a` drives round a closed way what the ways cut out in the planes `(ζ_a, Φ_a)`. **`rest_no_push`**: where the fields are at rest, `ζ = 0`, it makes no new vortex.
* **`fixed_mass_no_spin`**: if the field is pulled back and the same mass `μ` is taken off everywhere, then `b = μa`, and the electron's field has no vortex. So what makes its two numbers two is that the mass changes from place to place.
* **`small_triangle`**: for small triangles in a smooth field the area is the vorticity `∇a × ∇b` through the triangle. **`vortex_line`**: along `∇a × ∇b` neither number changes, so nor does the bare mass `massPot (9a − b)`; and a flow `a∇b` has no helicity.

**What it teaches.** The number of fields decides what can turn. One number at every site has slopes, and no way round a loop gains anything. Two numbers can, and the gain is an area. The electron has two, how much its wave differs along the roads and how much of it there is, but as long as its mass is one number everywhere they are one and the same. Its own field, which changes the mass from place to place, takes them apart. And the vortex lines of such a field keep both numbers, and so the bare mass: on them the electron meets no change.

**Triviality check.** `loop_is_area` is the formula for the area of a polygon. The content is `no_spin_iff` and where the electron stands with it.
**Put in:** that `a∇b` is read as a flow. No fluid is here and nothing is shown to move by it: the links of `electron_and_space` are 1 and do not know of it. This is the turning of a vortex, not the spin ½ of the electron.
**Tested outside Lean**, for given matter in space, both fields pulled back alike: with one mass everywhere the area is zero to 15 digits. With the mass of the place, one round lump makes next to none (the gradients cross at a sine of `0.006`, from the corners of the lattice), two like lumps no more, two unlike ones a sine up to `0.27`.

What is not here: the flow itself; a vortex that ends in a whole number.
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

/-- **With one number there is nothing round any closed way.** -/
theorem one_number {a b : X → ℝ} {α β c : ℝ} (h0 : α ≠ 0 ∨ β ≠ 0) (h : ∀ x, α * a x + β * b x = c) (p : ℕ → X) (n : ℕ) (hp : p n = p 0) : ∑ i ∈ Finset.range n, gained a b (p i) (p (i + 1)) = 0 := by
  rw [loop_is_area a b p n hp]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e1 := h (p 0); have e2 := h (p i); have e3 := h (p (i + 1))
  unfold cut
  rcases h0 with h0 | h0
  · refine (mul_eq_zero.1 (?_ : α * _ = 0)).resolve_left h0; linear_combination (b (p (i + 1)) - b (p 0)) / 2 * (e2 - e1) - (b (p i) - b (p 0)) / 2 * (e3 - e1)
  · refine (mul_eq_zero.1 (?_ : β * _ = 0)).resolve_left h0; linear_combination (a (p i) - a (p 0)) / 2 * (e3 - e1) - (a (p (i + 1)) - a (p 0)) / 2 * (e2 - e1)

/-- **No spin means one number.** Round every three sites there is nothing exactly if the two numbers of all sites lie on one line. -/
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

/-! ## The push of chapter 12 -/

variable {k : Type*} [Fintype k]

/-- **What the fields drive round a closed way.** With the chemical potentials `ζ` of the fields `Φ` the force `Σ ζ ∇Φ` adds up, round a closed way, to the areas that the way cuts out in the planes `(ζ, Φ)`. -/
theorem push_is_area (ζ Φ : k → X → ℝ) (p : ℕ → X) (n : ℕ) (hp : p n = p 0) : ∑ i ∈ Finset.range n, ∑ r, gained (ζ r) (Φ r) (p i) (p (i + 1)) = ∑ r, ∑ i ∈ Finset.range n, cut (ζ r) (Φ r) (p 0) (p i) (p (i + 1)) := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => loop_is_area _ _ p n hp

/-- Where all potentials are the same at all sites, at rest for one, nothing is driven round. -/
theorem rest_no_push (ζ Φ : k → X → ℝ) (c : k → ℝ) (h : ∀ r x, ζ r x = c r) (p : ℕ → X) (n : ℕ) (hp : p n = p 0) : ∑ i ∈ Finset.range n, ∑ r, gained (ζ r) (Φ r) (p i) (p (i + 1)) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun r _ => one_number (α := 1) (β := 0) (c := c r) (Or.inl one_ne_zero) (fun x => by rw [h]; ring) p n hp

end Area

/-! ## The electron's two numbers -/

section Electron

/-- **With one mass everywhere the electron's field does not turn.** Let the curvature answer both numbers with the same pull back `l > 0`, and let the same `μ` be taken off at every site. Then `b = μa`, and there is nothing round any closed way. -/
theorem fixed_mass_no_spin {K l γ μ M : ℝ} (hK : 0 < K) (hl : 0 < l) {D a b : (Fin 4 → ℤ) → ℝ} (ha : ∀ x, K * spread here a x - l * a x = -(γ * D x)) (hb : ∀ x, K * spread here b x - l * b x = -(γ * (μ * D x))) (ba : ∀ x, |a x| ≤ M) (bb : ∀ x, |b x| ≤ M) :
    (∀ x, b x = μ * a x) ∧ ∀ (p : ℕ → Fin 4 → ℤ) (n : ℕ), p n = p 0 → ∑ i ∈ Finset.range n, gained a b (p i) (p (i + 1)) = 0 := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (ba 0)
  have e : b = fun x => μ * a x := one_field (d := here) (M := max M (|μ| * M)) hK hl (ρ := fun x => γ * (μ * D x)) hb
    (fun x => by rw [spread_mul]; linear_combination μ * ha x) (fun x => (bb x).trans (le_max_left _ _))
    fun x => by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (ba x) (abs_nonneg _)).trans (le_max_right _ _)
  exact ⟨fun x => congrFun e x, fun p n hp => one_number (α := μ) (β := -1) (c := 0) (Or.inr (by norm_num)) (fun x => by rw [congrFun e x]; ring) p n hp⟩

end Electron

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

/-- **Along a vortex line neither number changes**, so nor does `9a − b`, on which the bare mass depends; and the flow `a∇b` has no part along its own vorticity. -/
theorem vortex_line (g h : Fin 3 → ℝ) (t : ℝ) : crossProduct g h ⬝ᵥ g = 0 ∧ crossProduct g h ⬝ᵥ h = 0 ∧ crossProduct g h ⬝ᵥ ((9 : ℝ) • g - h) = 0 ∧ crossProduct g h ⬝ᵥ (t • h) = 0 := by
  have a : crossProduct g h ⬝ᵥ g = 0 := by rw [dotProduct_comm]; exact dot_self_cross g h
  have b : crossProduct g h ⬝ᵥ h = 0 := by rw [dotProduct_comm]; exact dot_cross_self g h
  refine ⟨a, b, ?_, ?_⟩
  · rw [dotProduct_sub, dotProduct_smul, a, b]; simp
  · rw [dotProduct_smul, b]; simp

end Smooth

end RH.ThesisDirac
