import Vendor.Whole.Jan01.OneAction.Curved

/-!
# One action for the electron, light and the curvature of the 24 ways

Second file of the folder. Tom, 2027-01-01: "fix and stich if you need to".

**Where it was.** `OneLagrangian.action` has the electron and light: vary the sites and it is Dirac's equation, vary the angles and it is Maxwell's. `ThesisDirac.WaysEinstein` has the curvature of the ways set equal to a load, and the load of the electron by the length of a way (`load_by_length`). Its record says: "Not here: the two with gravity in one action."

**In plain words.** On every way stands an angle, which is light, and a change of its length, which is gravity; on every site the electron. One sum, three terms: the curvature of the lengths, the squares of the angles round the triangles, and the electron's hop. Longer ways carry less of both. Let it rest against every change, and there are three equations.

* **`sites_of_whole`**: against the field at the sites: Dirac's equation in these lengths.
* **`angles_of_whole`**: against the angles: Maxwell's equation in these lengths, with the electron's current.
* **`lengths_of_whole`**: against the lengths: on every way the curvature is balanced by what light and the electron press on it. `EinsteinMaxwell.lean` says that for long waves this is Einstein's equation with the stress of light.
* **`charge_kept_in`**: where light is at rest the electron's current is kept at every site, in any lengths. **`load_kept_in`**: where the curvature is at rest what light and the electron press on the 24 ways of a site, each along its way, adds up to nothing. The first is because the angles cannot see a turning of the phases, the second because the curvature cannot see a moving of the sites. Neither asks anything of the electron.
* `whole_flat`: with no change of the lengths it is the action of `OneLagrangian`.

**What it teaches.** Light can be at rest only where charge is kept, and the curvature only where the load is. For long waves the second is that energy and momentum are kept: along the 24 ways the load adds up to `4 ∂·T` (`RH.ThesisDirac.third_keeps`). Both are exact on the lattice, before any limit.

**Triviality check.** Every term is a square or a product in each field, so each slope is one sum by parts over the lattice. The content is that the curvature is symmetric (`bend_pair`, from `rule_symm`) and blind (`bend_kept`), and that the triangles cancel round a site in any lengths (`feelIn_closed`). That charge and momentum are kept because of these two freedoms is Noether's second theorem.

**Put in:** the two strengths, `a` for the curvature and `κ` for light; how the costs depend on the lengths, to first order: for the electron the rule of `weights_of_metric`, for light the same rule for a triangle (`hold`). The action of the curvature is to second order, so this is gravity in a weak field. The lattice's time is one of four alike directions. And the action of the curvature is not positive, as Einstein's is not: these are fields at rest, and not at a least.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneAction

open Matrix Filter Topology RH.ThesisDirac
open RH.OneLagrangian hiding round
attribute [-instance] Classical.decEq Classical.propDecidable

variable {S : Type*} [AddCommGroup S] (d : Way →+ S)

/-! ## The electron in lengths that change -/

/-- **The weight of a way whose length has changed**: `1 − ¾(ψ − tr h)`, the rule of `RH.ThesisDirac.weights_of_metric` to first order. -/
def ease (ψ : S → Way → ℝ) (x : S) (v : Way) : ℝ := 1 - 3 / 4 * (ψ x v - mean ψ x)

/-- What the electron loads on a way: the part of its energy that the weight multiplies. -/
def loaded (η χ : S → Fin 4 → ℂ) (θ : S → Way → ℝ) (x : S) (v : Way) : ℂ := 1 / 4 * (η x ⬝ᵥ χ x) + hop d η χ θ x v

/-- **The electron's operator in lengths that change**: every way with its weight, and the mass with the volume of the site. -/
def diracIn (ψ : S → Way → ℝ) (m : S → ℂ) (θ : S → Way → ℝ) (χ : S → Fin 4 → ℂ) (x : S) : Fin 4 → ℂ :=
  (1 / 12 : ℂ) • ∑ v ∈ ways, (ease ψ x v : ℂ) • ((3 : ℂ) • (χ x - Complex.exp (Complex.I * θ x v) • χ (x + d v)) + slash v *ᵥ (Complex.exp (Complex.I * θ x v) • χ (x + d v))) - (((1 + 1 / 2 * mean ψ x : ℝ) : ℂ) * m x) • χ x

theorem diracIn_flat (m : S → ℂ) (θ : S → Way → ℝ) (χ : S → Fin 4 → ℂ) (x : S) : diracIn d (fun _ _ => 0) m θ χ x = hopDirac d m θ χ x := by
  simp [diracIn, hopDirac, ease, mean]

/-- **The energy at a site is a sum over its ways**, each with its weight, less the mass with the volume. -/
theorem diracIn_site (ψ : S → Way → ℝ) (m : S → ℂ) (θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) (x : S) :
    η x ⬝ᵥ diracIn d ψ m θ χ x = ∑ v ∈ ways, (ease ψ x v : ℂ) * loaded d η χ θ x v - ((1 + 1 / 2 * mean ψ x : ℝ) : ℂ) * (m x * (η x ⬝ᵥ χ x)) := by
  rw [diracIn, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_sum, smul_eq_mul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [loaded, hop, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_smul, Matrix.mulVec_smul, dotProduct_smul]
  simp only [smul_eq_mul]; ring

/-- **What the electron presses on a way**: how its energy answers the length of the way. -/
def weighs (m : S → ℂ) (θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) (x : S) (v : Way) : ℂ :=
  -(3 / 4) * loaded d η χ θ x v + (1 / 16 * ∑ w ∈ ways, loaded d η χ θ x w - 1 / 24 * (m x * (η x ⬝ᵥ χ x)))

/-- **The electron's current in lengths that change.** -/
def flowIn (ψ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) (θ : S → Way → ℝ) (x : S) (v : Way) : ℂ := (ease ψ x v : ℂ) * hop d η χ θ x v - (ease ψ (x + d v) (-v) : ℂ) * hop d η χ θ (x + d v) (-v)

theorem flowIn_flat (η χ : S → Fin 4 → ℂ) (θ : S → Way → ℝ) (x : S) (v : Way) : flowIn d (fun _ _ => 0) η χ θ x v = flow d η χ θ x v := by
  simp [flowIn, flow, ease, mean]

section Closed
variable [Fintype S]

/-- **How the electron answers the lengths.** -/
theorem electron_lengths (ψ φ : S → Way → ℝ) (m : S → ℂ) (θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) :
    HasDerivAt (fun s : ℝ => ∑ x, η x ⬝ᵥ diracIn d (fun x v => ψ x v + s * φ x v) m θ χ x) (∑ x, ∑ v ∈ ways, (φ x v : ℂ) * weighs d m θ η χ x v) 0 := by
  have M : ∀ (s : ℝ) x, mean (fun x v => ψ x v + s * φ x v) x = mean ψ x + s * mean φ x := fun s x => by simp only [mean, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have site : ∀ x, ∑ v ∈ ways, (φ x v : ℂ) * weighs d m θ η χ x v = ∑ v ∈ ways, ((-(3 / 4) * (φ x v - mean φ x) : ℝ) : ℂ) * loaded d η χ θ x v - ((1 / 2 * mean φ x : ℝ) : ℂ) * (m x * (η x ⬝ᵥ χ x)) := fun x => by
    have a : ∑ v ∈ ways, (φ x v : ℂ) = 12 * (mean φ x : ℂ) := by rw [mean]; push_cast; ring
    have b : ∑ v ∈ ways, (φ x v : ℂ) * weighs d m θ η χ x v = -(3 / 4) * ∑ v ∈ ways, (φ x v : ℂ) * loaded d η χ θ x v + (∑ v ∈ ways, (φ x v : ℂ)) * (1 / 16 * ∑ w ∈ ways, loaded d η χ θ x w - 1 / 24 * (m x * (η x ⬝ᵥ χ x))) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by rw [weighs]; ring
    have c : ∑ v ∈ ways, ((-(3 / 4) * (φ x v - mean φ x) : ℝ) : ℂ) * loaded d η χ θ x v = -(3 / 4) * ∑ v ∈ ways, (φ x v : ℂ) * loaded d η χ θ x v + 3 / 4 * (mean φ x : ℂ) * ∑ v ∈ ways, loaded d η χ θ x v := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by push_cast; ring
    rw [b, a, c]; push_cast; ring
  have e : (fun s : ℝ => ∑ x, η x ⬝ᵥ diracIn d (fun x v => ψ x v + s * φ x v) m θ χ x) = fun s : ℝ => ∑ x, η x ⬝ᵥ diracIn d ψ m θ χ x + (s : ℂ) * ∑ x, ∑ v ∈ ways, (φ x v : ℂ) * weighs d m θ η χ x v := by
    funext s
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have w : ∑ v ∈ ways, (ease (fun x v => ψ x v + s * φ x v) x v : ℂ) * loaded d η χ θ x v = ∑ v ∈ ways, (ease ψ x v : ℂ) * loaded d η χ θ x v + (s : ℂ) * ∑ v ∈ ways, ((-(3 / 4) * (φ x v - mean φ x) : ℝ) : ℂ) * loaded d η χ θ x v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by rw [ease, ease, M]; push_cast; ring
    rw [diracIn_site, diracIn_site, site, w, M]; push_cast; ring
  rw [e]
  have l : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  exact ((l.mul_const _).const_add _).congr_deriv (one_mul _)

/-- **How the electron answers the angles.** -/
theorem electron_angles (ψ : S → Way → ℝ) (m : S → ℂ) (θ δ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) :
    HasDerivAt (fun s : ℝ => ∑ x, η x ⬝ᵥ diracIn d ψ m (fun x v => θ x v + s * δ x v) χ x) (Complex.I * ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * ((ease ψ x v : ℂ) * hop d η χ θ x v)) 0 := by
  simp only [diracIn_site]
  have one : ∀ x v, HasDerivAt (fun s : ℝ => (ease ψ x v : ℂ) * loaded d η χ (fun x v => θ x v + s * δ x v) x v) (Complex.I * ((δ x v : ℂ) * ((ease ψ x v : ℂ) * hop d η χ θ x v))) 0 := fun x v => by
    have E : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((θ x v + s * δ x v : ℝ) : ℂ))) (Complex.exp (Complex.I * θ x v) * (Complex.I * δ x v)) 0 := by
      have l : HasDerivAt (fun s : ℝ => Complex.I * ((θ x v + s * δ x v : ℝ) : ℂ)) (Complex.I * δ x v) 0 := by
        have := (((hasDerivAt_id' (0 : ℝ)).mul_const (δ x v)).const_add (θ x v)).ofReal_comp.const_mul Complex.I
        simpa using this
      have := l.cexp; simpa using this
    have := (((E.const_mul (1 / 12 : ℂ)).mul_const (η x ⬝ᵥ ((slash v - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ χ (x + d v)))).const_add (1 / 4 * (η x ⬝ᵥ χ x))).const_mul (ease ψ x v : ℂ)
    refine this.congr_deriv ?_
    rw [hop]; ring
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun x _ => ?_
  rw [Finset.mul_sum]
  exact (HasDerivAt.fun_sum fun v _ => one x v).sub_const _

/-! ## To rest against every change -/

/-- Nothing is left against any change of the angles exactly if the two ends of every way agree. -/
theorem back_rest (G : S → Way → ℂ) : (∀ δ, Back d δ → ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * G x v = 0) ↔ ∀ x, ∀ v ∈ ways, G x v - G (x + d v) (-v) = 0 := by
  constructor
  · intro h x₀ v₀ hv₀
    classical
    let δ : S → Way → ℝ := fun x v => (if x = x₀ ∧ v = v₀ then 1 else 0) - if x = x₀ + d v₀ ∧ v = -v₀ then 1 else 0
    have hδ : Back d δ := fun x v => by
      have a : (x + d v = x₀ ∧ -v = v₀) ↔ (x = x₀ + d v₀ ∧ v = -v₀) := by
        constructor
        · rintro ⟨rfl, rfl⟩; simp
        · rintro ⟨rfl, rfl⟩; simp
      have b : (x + d v = x₀ + d v₀ ∧ -v = -v₀) ↔ (x = x₀ ∧ v = v₀) := by
        constructor
        · rintro ⟨p, q⟩; have := neg_injective q; subst this; exact ⟨add_right_cancel p, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      simp only [δ, a, b]; ring
    have p : ∀ (y : S) (u : Way), u ∈ ways → ∑ x, ∑ v ∈ ways, ((if x = y ∧ v = u then (1 : ℝ) else 0 : ℝ) : ℂ) * G x v = G y u := fun y u hu => by
      rw [Finset.sum_eq_single y (fun x _ hx => Finset.sum_eq_zero fun v _ => by rw [if_neg fun c => hx c.1]; simp) fun c => absurd (Finset.mem_univ _) c,
        Finset.sum_eq_single u (fun v _ hv => by rw [if_neg fun c => hv c.2]; simp) fun c => absurd hu c]
      simp
    have z := h δ hδ
    have t : ∀ x v, (δ x v : ℂ) * G x v = ((if x = x₀ ∧ v = v₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * G x v - ((if x = x₀ + d v₀ ∧ v = -v₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * G x v := fun x v => by simp only [δ]; push_cast; ring
    simp only [t, Finset.sum_sub_distrib] at z
    rwa [p _ _ hv₀, p _ _ (ways_neg _ hv₀)] at z
  · intro h δ hδ
    have b := both_ends d hδ G
    rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun v hv => by rw [h x v hv, mul_zero]] at b
    exact (mul_eq_zero.1 b.symm).resolve_left two_ne_zero

/-- Nothing is left against any change of the lengths exactly if the two ends of every way cancel. -/
theorem same_rest (G : S → Way → ℂ) : (∀ φ, Same d φ → ∑ x, ∑ v ∈ ways, (φ x v : ℂ) * G x v = 0) ↔ ∀ x, ∀ v ∈ ways, G x v + G (x + d v) (-v) = 0 := by
  have ends : ∀ φ : S → Way → ℝ, Same d φ → ∑ x, ∑ v ∈ ways, (φ x v : ℂ) * (G x v + G (x + d v) (-v)) = 2 * ∑ x, ∑ v ∈ ways, (φ x v : ℂ) * G x v := fun φ hφ => by
    have e : ∑ x, ∑ v ∈ ways, (φ x v : ℂ) * G (x + d v) (-v) = ∑ x, ∑ v ∈ ways, (φ x v : ℂ) * G x v := by
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun x v => (φ x v : ℂ) * G x v)]
      refine Finset.sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => ways_neg v hv) (fun v hv => ways_neg v hv) (fun v _ => neg_neg v) (fun v _ => neg_neg v) fun v _ => ?_
      rw [← Equiv.sum_comp (Equiv.addRight (d v)) fun x => (φ x (-v) : ℂ) * G x (-v)]
      exact Finset.sum_congr rfl fun x _ => by rw [Equiv.coe_addRight, hφ]
    simp only [mul_add, Finset.sum_add_distrib]; rw [e]; ring
  constructor
  · intro h x₀ v₀ hv₀
    classical
    let φ : S → Way → ℝ := fun x v => (if x = x₀ ∧ v = v₀ then 1 else 0) + if x = x₀ + d v₀ ∧ v = -v₀ then 1 else 0
    have hφ : Same d φ := fun x v => by
      have a : (x + d v = x₀ ∧ -v = v₀) ↔ (x = x₀ + d v₀ ∧ v = -v₀) := by
        constructor
        · rintro ⟨rfl, rfl⟩; simp
        · rintro ⟨rfl, rfl⟩; simp
      have b : (x + d v = x₀ + d v₀ ∧ -v = -v₀) ↔ (x = x₀ ∧ v = v₀) := by
        constructor
        · rintro ⟨p, q⟩; have := neg_injective q; subst this; exact ⟨add_right_cancel p, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      simp only [φ, a, b]; ring
    have p : ∀ (y : S) (u : Way), u ∈ ways → ∑ x, ∑ v ∈ ways, ((if x = y ∧ v = u then (1 : ℝ) else 0 : ℝ) : ℂ) * G x v = G y u := fun y u hu => by
      rw [Finset.sum_eq_single y (fun x _ hx => Finset.sum_eq_zero fun v _ => by rw [if_neg fun c => hx c.1]; simp) fun c => absurd (Finset.mem_univ _) c,
        Finset.sum_eq_single u (fun v _ hv => by rw [if_neg fun c => hv c.2]; simp) fun c => absurd hu c]
      simp
    have z := h φ hφ
    have t : ∀ x v, (φ x v : ℂ) * G x v = ((if x = x₀ ∧ v = v₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * G x v + ((if x = x₀ + d v₀ ∧ v = -v₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * G x v := fun x v => by simp only [φ]; push_cast; ring
    simp only [t, Finset.sum_add_distrib] at z
    rwa [p _ _ hv₀, p _ _ (ways_neg _ hv₀)] at z
  · intro h φ hφ
    have b := ends φ hφ
    rw [Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun v hv => by rw [h x v hv, mul_zero]] at b
    exact (mul_eq_zero.1 b.symm).resolve_left two_ne_zero

/-! ## The one action -/

/-- **The one action**: the curvature of the lengths with the strength `a`, the angles round the triangles with the strength `κ`, and the electron's hop, each in the lengths `ψ`. -/
def whole (a κ : ℝ) (m : S → ℂ) (ψ θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) : ℂ := ((a * curving d ψ + κ * lightIn d ψ θ : ℝ) : ℂ) + ∑ x, η x ⬝ᵥ diracIn d ψ m θ χ x

/-- With no change of the lengths it is the action of the electron and light. -/
theorem whole_flat (a κ : ℝ) (m : S → ℂ) (θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) : whole d a κ m (fun _ _ => 0) θ η χ = action d κ m θ η χ := by
  have c : curving d (fun (_ : S) (_ : Way) => (0 : ℝ)) = 0 := by simp [curving]
  simp only [whole, c, lightIn_flat, diracIn_flat, action, mul_zero, zero_add]; ring

/-- **Vary the sites: Dirac's equation, in these lengths.** -/
theorem sites_of_whole (a κ : ℝ) (m : S → ℂ) (ψ θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) :
    (∀ ζ : S → Fin 4 → ℂ, HasDerivAt (fun s : ℂ => whole d a κ m ψ θ (fun x => η x + s • ζ x) χ) 0 0) ↔ ∀ x, diracIn d ψ m θ χ x = 0 := by
  have D : ∀ ζ : S → Fin 4 → ℂ, HasDerivAt (fun s : ℂ => whole d a κ m ψ θ (fun x => η x + s • ζ x) χ) (∑ x, ζ x ⬝ᵥ diracIn d ψ m θ χ x) 0 := fun ζ => by
    have h := (((hasDerivAt_id' (0 : ℂ)).mul_const (∑ x, ζ x ⬝ᵥ diracIn d ψ m θ χ x)).const_add (∑ x, η x ⬝ᵥ diracIn d ψ m θ χ x)).const_add ((a * curving d ψ + κ * lightIn d ψ θ : ℝ) : ℂ)
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [whole, add_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  constructor
  · intro h x
    classical
    funext i
    have z := (D (Pi.single x (Pi.single i 1))).unique (h _)
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_dotProduct]) fun c => absurd (Finset.mem_univ _) c, Pi.single_eq_same, single_one_dotProduct] at z
    exact z
  · intro h ζ
    have := D ζ
    simpa only [h, dotProduct_zero, Finset.sum_const_zero] using this

/-- **Vary the angles: Maxwell's equation, in these lengths**, with the electron's current as its source. -/
theorem angles_of_whole (a κ : ℝ) (m : S → ℂ) {ψ θ : S → Way → ℝ} (hψ : Same d ψ) (hθ : Back d θ) (η χ : S → Fin 4 → ℂ) :
    (∀ δ : S → Way → ℝ, Back d δ → HasDerivAt (fun s : ℝ => whole d a κ m ψ (fun x v => θ x v + s * δ x v) η χ) 0 0) ↔
      ∀ x, ∀ v ∈ ways, ((6 * κ * feelIn d ψ θ x v : ℝ) : ℂ) + Complex.I * flowIn d ψ η χ θ x v = 0 := by
  let G : S → Way → ℂ := fun x v => ((3 * κ * feelIn d ψ θ x v : ℝ) : ℂ) + Complex.I * ((ease ψ x v : ℂ) * hop d η χ θ x v)
  have D : ∀ δ : S → Way → ℝ, HasDerivAt (fun s : ℝ => whole d a κ m ψ (fun x v => θ x v + s * δ x v) η χ) (∑ x, ∑ v ∈ ways, (δ x v : ℂ) * G x v) 0 := fun δ => by
    have h := ((((light_angles d (δ := δ) hψ hθ).const_mul κ).const_add (a * curving d ψ)).ofReal_comp).add (electron_angles d ψ m θ δ η χ)
    refine h.congr_deriv ?_
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, G]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by push_cast; ring
  rw [show (∀ δ : S → Way → ℝ, Back d δ → HasDerivAt (fun s : ℝ => whole d a κ m ψ (fun x v => θ x v + s * δ x v) η χ) 0 0) ↔ ∀ δ, Back d δ → ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * G x v = 0 from
    forall₂_congr fun δ _ => ⟨fun h => (D δ).unique h, fun h => (D δ).congr_deriv h⟩, back_rest d G]
  refine forall_congr' fun x => forall₂_congr fun v _ => ?_
  rw [show G x v - G (x + d v) (-v) = ((6 * κ * feelIn d ψ θ x v : ℝ) : ℂ) + Complex.I * flowIn d ψ η χ θ x v by simp only [G, feelIn_back d hψ hθ, flowIn]; push_cast; ring]

/-- What light presses on a way, met from both ends. -/
def lightLoad (θ : S → Way → ℝ) (x : S) (v : Way) : ℝ := pressed d θ x v + pressed d θ (x + d v) (-v)

/-- What the electron presses on a way, met from both ends. -/
def electronLoad (m : S → ℂ) (θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) (x : S) (v : Way) : ℂ := weighs d m θ η χ x v + weighs d m θ η χ (x + d v) (-v)

/-- **Vary the lengths: the curvature of every way is balanced by what light and the electron press on it.** -/
theorem lengths_of_whole (a κ : ℝ) (m : S → ℂ) {ψ θ : S → Way → ℝ} (hψ : Same d ψ) (hθ : Back d θ) (η χ : S → Fin 4 → ℂ) :
    (∀ φ : S → Way → ℝ, Same d φ → HasDerivAt (fun s : ℝ => whole d a κ m (fun x v => ψ x v + s * φ x v) θ η χ) 0 0) ↔
      ∀ x, ∀ v ∈ ways, ((2 * a * bend d ψ x v + κ * lightLoad d θ x v : ℝ) : ℂ) + electronLoad d m θ η χ x v = 0 := by
  let G : S → Way → ℂ := fun x v => ((a * bend d ψ x v + κ * pressed d θ x v : ℝ) : ℂ) + weighs d m θ η χ x v
  have D : ∀ φ : S → Way → ℝ, HasDerivAt (fun s : ℝ => whole d a κ m (fun x v => ψ x v + s * φ x v) θ η χ) (∑ x, ∑ v ∈ ways, (φ x v : ℂ) * G x v) 0 := fun φ => by
    have h := ((((curving_varied d ψ φ).const_mul a).add ((light_lengths d ψ hθ φ).const_mul κ)).ofReal_comp).add (electron_lengths d ψ φ m θ η χ)
    refine h.congr_deriv ?_
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, G]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by push_cast; ring
  rw [show (∀ φ : S → Way → ℝ, Same d φ → HasDerivAt (fun s : ℝ => whole d a κ m (fun x v => ψ x v + s * φ x v) θ η χ) 0 0) ↔ ∀ φ, Same d φ → ∑ x, ∑ v ∈ ways, (φ x v : ℂ) * G x v = 0 from
    forall₂_congr fun φ _ => ⟨fun h => (D φ).unique h, fun h => (D φ).congr_deriv h⟩, same_rest d G]
  refine forall_congr' fun x => forall₂_congr fun v hv => ?_
  rw [show G x v + G (x + d v) (-v) = ((2 * a * bend d ψ x v + κ * lightLoad d θ x v : ℝ) : ℂ) + electronLoad d m θ η χ x v by simp only [G, bend_back d hψ x hv, lightLoad, electronLoad]; push_cast; ring]

end Closed

/-! ## What is kept -/

/-- **Charge is kept because light is at rest**, in any lengths: where Maxwell's equation holds on the ways of a site, as much of the electron's current goes out as comes in. -/
theorem charge_kept_in {κ : ℝ} {ψ θ : S → Way → ℝ} (hψ : Same d ψ) (hθ : Back d θ) {η χ : S → Fin 4 → ℂ} {x : S}
    (h : ∀ v ∈ ways, ((6 * κ * feelIn d ψ θ x v : ℝ) : ℂ) + Complex.I * flowIn d ψ η χ θ x v = 0) : ∑ v ∈ ways, flowIn d ψ η χ θ x v = 0 := by
  have s := Finset.sum_congr rfl h
  rw [Finset.sum_add_distrib, Finset.sum_const_zero, ← Finset.mul_sum] at s
  have z : ∑ v ∈ ways, ((6 * κ * feelIn d ψ θ x v : ℝ) : ℂ) = 0 := by rw [← Complex.ofReal_sum, ← Finset.mul_sum, feelIn_closed d hψ hθ, mul_zero, Complex.ofReal_zero]
  rw [z, zero_add] at s
  exact (mul_eq_zero.1 s).resolve_left Complex.I_ne_zero

/-- **The load is kept because the curvature is at rest**: where the equation of the lengths holds on the ways of a site, what light and the electron press on its 24 ways, each along its way, adds up to nothing. -/
theorem load_kept_in {a κ : ℝ} {m : S → ℂ} {ψ θ : S → Way → ℝ} (hψ : Same d ψ) {η χ : S → Fin 4 → ℂ} {x : S}
    (h : ∀ v ∈ ways, ((2 * a * bend d ψ x v + κ * lightLoad d θ x v : ℝ) : ℂ) + electronLoad d m θ η χ x v = 0) (μ : Fin 4) :
    ∑ v ∈ ways, (v μ : ℂ) * (((κ * lightLoad d θ x v : ℝ) : ℂ) + electronLoad d m θ η χ x v) = 0 := by
  have b : ∑ v ∈ ways, (v μ : ℂ) * ((2 * a * bend d ψ x v : ℝ) : ℂ) = 0 := by
    have k := bend_kept d hψ x μ
    have e : ∑ v ∈ ways, (v μ : ℂ) * ((2 * a * bend d ψ x v : ℝ) : ℂ) = ((2 * a * ∑ v ∈ ways, (v μ : ℝ) * bend d ψ x v : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; push_cast; exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, k, mul_zero, Complex.ofReal_zero]
  have t : ∑ v ∈ ways, (v μ : ℂ) * ((2 * a * bend d ψ x v : ℝ) : ℂ) + ∑ v ∈ ways, (v μ : ℂ) * (((κ * lightLoad d θ x v : ℝ) : ℂ) + electronLoad d m θ η χ x v) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun v hv => ?_
    have := h v hv; push_cast at this ⊢; linear_combination (v μ : ℂ) * this
  rwa [b, zero_add] at t

end RH.OneAction
