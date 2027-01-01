import Vendor.Whole.Jan01.OneLagrangian.Light

/-!
# One action on the 24 ways: vary the sites and it is Dirac's equation, vary the phases and it is Maxwell's

Tom, 2027-01-01: "we should be able to derive them we've done it before we have the langrinaigna", "so wire them up".

**In plain words.** Space-time is the lattice of the folder `ThesisDirac`, where a site has 24 ways out. The electron sits on the sites, light is an angle on each way. The action has two terms: the electron's hop, which takes the angle of the way along, and a cost for the angle that is left when one goes round a triangle of ways. `WayPhases.lean` has both terms and says that Maxwell's equation is not there. Here it is.

* **`dirac_of_action`**: the action rests against every change of the one field at the sites exactly if the other obeys Dirac's equation with Wilson's term. It is the tree's operator (`action_site`).
* **`maxwell_of_action`**: it rests against every change of the angles exactly if on every way `6κ` times what the triangles say (`feel`) is `−i` times what the electron sends over the way and not back (`flow`). That is Maxwell's equation on the lattice; `Limit.lean` takes the spacing to zero.
* **`charge_kept`**: then what flows out of a site is nothing. It needs no equation for the electron: round a site the triangles cancel (`feel_closed`). **`charge_kept_electron`**: and the electron's own equation says the same (`RH.ThesisDirac.current_kept`). So light can only be sourced by what is kept, and the electron's current is.

**What is put in**: the cost `κ` of the triangles. It is the strength of the charge, and no theorem here gives its value.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Matrix Filter Topology RH.ThesisDirac
attribute [-instance] Classical.decEq Classical.propDecidable

variable {S : Type*} [AddCommGroup S] (d : Way →+ S)

/-! ## The electron: what hops over a way -/

/-- **The hop over the way `v`**, with its angle. -/
def hop (η χ : S → Fin 4 → ℂ) (θ : S → Way → ℝ) (x : S) (v : Way) : ℂ := 1 / 12 * Complex.exp (Complex.I * θ x v) * (η x ⬝ᵥ ((slash v - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ χ (x + d v)))

/-- **The electron's current on the way `v`**: what hops over it less what hops back. -/
def flow (η χ : S → Fin 4 → ℂ) (θ : S → Way → ℝ) (x : S) (v : Way) : ℂ := hop d η χ θ x v - hop d η χ θ (x + d v) (-v)

/-- The electron's operator: Dirac's with Wilson's term, on any lattice with these ways. -/
def hopDirac (m : S → ℂ) (θ : S → Way → ℝ) (χ : S → Fin 4 → ℂ) (x : S) : Fin 4 → ℂ :=
  (1 / 12 : ℂ) • ∑ v ∈ ways, ((3 : ℂ) • (χ x - Complex.exp (Complex.I * θ x v) • χ (x + d v)) + slash v *ᵥ (Complex.exp (Complex.I * θ x v) • χ (x + d v))) - m x • χ x

/-- **It is the tree's operator**: seen from the open lattice, `hopDirac` is `RH.ThesisDirac.openWilson` with even weights. -/
theorem hop_is_open (m : S → ℂ) (θ : S → Way → ℝ) (χ : S → Fin 4 → ℂ) (y : Way) :
    hopDirac d m θ χ (d y) = openWilson (fun _ _ => 1) (fun y => m (d y)) (fun y v => Complex.exp (Complex.I * θ (d y) v)) (fun y => χ (d y)) y := by
  simp only [hopDirac, openWilson, map_add, Complex.ofReal_one, one_smul]

theorem hop_is_sent (η χ : S → Fin 4 → ℂ) (θ : S → Way → ℝ) (y v : Way) :
    hop d η χ θ (d y) v = sent (fun _ _ => 1) (fun y v => Complex.exp (Complex.I * θ (d y) v)) (fun y => η (d y)) (fun y => χ (d y)) y v := by
  simp only [hop, sent, map_add, Complex.ofReal_one, one_mul]

/-- **The energy at a site**: what stays, and what is sent over the ways. -/
theorem action_site (m : S → ℂ) (θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) (x : S) : η x ⬝ᵥ hopDirac d m θ χ x = (6 - m x) * (η x ⬝ᵥ χ x) + ∑ v ∈ ways, hop d η χ θ x v := by
  have e : ∀ v, hop d η χ θ x v = 1 / 12 * (η x ⬝ᵥ (slash v *ᵥ (Complex.exp (Complex.I * θ x v) • χ (x + d v))) - 3 * (η x ⬝ᵥ (Complex.exp (Complex.I * θ x v) • χ (x + d v)))) := fun v => by
    rw [hop, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  simp only [e]
  rw [hopDirac, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_sum, smul_eq_mul, smul_eq_mul, ← Finset.mul_sum]
  have f : ∀ v, η x ⬝ᵥ ((3 : ℂ) • (χ x - Complex.exp (Complex.I * θ x v) • χ (x + d v)) + slash v *ᵥ (Complex.exp (Complex.I * θ x v) • χ (x + d v))) =
      3 * (η x ⬝ᵥ χ x) + (η x ⬝ᵥ (slash v *ᵥ (Complex.exp (Complex.I * θ x v) • χ (x + d v))) - 3 * (η x ⬝ᵥ (Complex.exp (Complex.I * θ x v) • χ (x + d v)))) := fun v => by
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]; ring
  simp only [f]
  rw [Finset.sum_add_distrib, Finset.sum_const, ways_card, nsmul_eq_mul]; push_cast; ring

section Closed
variable [Fintype S]

/-- **The one action**, on a lattice closed on itself: the electron's hop, and the cost `κ` of the angles round the triangles. -/
def action (κ : ℝ) (m : S → ℂ) (θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) : ℂ := ∑ x, η x ⬝ᵥ hopDirac d m θ χ x + (κ * lightCost d θ : ℝ)

/-- **Vary the sites: Dirac's equation.** -/
theorem dirac_of_action (κ : ℝ) (m : S → ℂ) (θ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) :
    (∀ ζ : S → Fin 4 → ℂ, HasDerivAt (fun s : ℂ => action d κ m θ (fun x => η x + s • ζ x) χ) 0 0) ↔ ∀ x, hopDirac d m θ χ x = 0 := by
  have D : ∀ ζ : S → Fin 4 → ℂ, HasDerivAt (fun s : ℂ => action d κ m θ (fun x => η x + s • ζ x) χ) (∑ x, ζ x ⬝ᵥ hopDirac d m θ χ x) 0 := fun ζ => by
    have h := (((hasDerivAt_id' (0 : ℂ)).mul_const (∑ x, ζ x ⬝ᵥ hopDirac d m θ χ x)).const_add (∑ x, η x ⬝ᵥ hopDirac d m θ χ x)).add_const ((κ * lightCost d θ : ℝ) : ℂ)
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [action, add_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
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

theorem hop_varied (m : S → ℂ) (θ δ : S → Way → ℝ) (η χ : S → Fin 4 → ℂ) :
    HasDerivAt (fun s : ℝ => ∑ x, η x ⬝ᵥ hopDirac d m (fun x v => θ x v + s * δ x v) χ x) (Complex.I * ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * hop d η χ θ x v) 0 := by
  simp only [action_site]
  have one : ∀ x v, HasDerivAt (fun s : ℝ => hop d η χ (fun x v => θ x v + s * δ x v) x v) (Complex.I * ((δ x v : ℂ) * hop d η χ θ x v)) 0 := fun x v => by
    have E : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((θ x v + s * δ x v : ℝ) : ℂ))) (Complex.exp (Complex.I * θ x v) * (Complex.I * δ x v)) 0 := by
      have l : HasDerivAt (fun s : ℝ => Complex.I * ((θ x v + s * δ x v : ℝ) : ℂ)) (Complex.I * δ x v) 0 := by
        have := (((hasDerivAt_id' (0 : ℝ)).mul_const (δ x v)).const_add (θ x v)).ofReal_comp.const_mul Complex.I
        simpa using this
      have := l.cexp; simpa using this
    have := (E.const_mul (1 / 12 : ℂ)).mul_const (η x ⬝ᵥ ((slash v - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ χ (x + d v)))
    refine this.congr_deriv ?_
    rw [hop]; ring
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun x _ => ?_
  rw [Finset.mul_sum]
  exact (HasDerivAt.fun_sum fun v _ => one x v).const_add _

/-- A sum over the ways of everything, each way met from both ends. -/
theorem both_ends {δ : S → Way → ℝ} (hδ : Back d δ) (f : S → Way → ℂ) : ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * (f x v - f (x + d v) (-v)) = 2 * ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * f x v := by
  have e : ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * f (x + d v) (-v) = -∑ x, ∑ v ∈ ways, (δ x v : ℂ) * f x v := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (f := fun x v => (δ x v : ℂ) * f x v), ← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => ways_neg v hv) (fun v hv => ways_neg v hv) (fun v _ => neg_neg v) (fun v _ => neg_neg v) fun v _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (d v)) fun x => (δ x (-v) : ℂ) * f x (-v), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, hδ]; push_cast; ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [e]; ring

/-- **Vary the phases: Maxwell's equation.** The action rests against every change of the angles exactly if on every way `6κ` times what the triangles say and `i` times the electron's current cancel. -/
theorem maxwell_of_action (κ : ℝ) (m : S → ℂ) {θ : S → Way → ℝ} (hθ : Back d θ) (η χ : S → Fin 4 → ℂ) :
    (∀ δ : S → Way → ℝ, Back d δ → HasDerivAt (fun s : ℝ => action d κ m (fun x v => θ x v + s * δ x v) η χ) 0 0) ↔
      ∀ x, ∀ v ∈ ways, ((6 * κ * feel d θ x v : ℝ) : ℂ) + Complex.I * flow d η χ θ x v = 0 := by
  let G : S → Way → ℂ := fun x v => ((6 * κ * feel d θ x v : ℝ) : ℂ) + Complex.I * flow d η χ θ x v
  have D : ∀ δ : S → Way → ℝ, Back d δ → HasDerivAt (fun s : ℝ => action d κ m (fun x v => θ x v + s * δ x v) η χ) (1 / 2 * ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * G x v) 0 := fun δ hδ => by
    have h := (hop_varied d m θ δ η χ).add (((light_varied d hθ hδ).const_mul κ).ofReal_comp)
    refine h.congr_deriv ?_
    have b := both_ends d hδ fun x v => hop d η χ θ x v
    have s : ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * G x v = ((6 * κ * ∑ x, ∑ v ∈ ways, δ x v * feel d θ x v : ℝ) : ℂ) + Complex.I * ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * flow d η χ θ x v := by
      push_cast
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, G]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
      push_cast; ring
    rw [s]; simp only [flow]; rw [b]; push_cast; ring
  have odd : ∀ x v, G (x + d v) (-v) = -G x v := fun x v => by
    simp only [G, flow, feel_back d hθ, neg_neg, map_neg, add_neg_cancel_right]; push_cast; ring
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
    have z := (D δ hδ).unique (h δ hδ)
    have p : ∀ (y : S) (u : Way), u ∈ ways → ∑ x, ∑ v ∈ ways, ((if x = y ∧ v = u then (1 : ℝ) else 0 : ℝ) : ℂ) * G x v = G y u := fun y u hu => by
      rw [Finset.sum_eq_single y (fun x _ hx => Finset.sum_eq_zero fun v _ => by rw [if_neg fun c => hx c.1]; simp) fun c => absurd (Finset.mem_univ _) c,
        Finset.sum_eq_single u (fun v _ hv => by rw [if_neg fun c => hv c.2]; simp) fun c => absurd hu c]
      simp
    have t : ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * G x v = 2 * G x₀ v₀ := by
      have : ∀ x v, (δ x v : ℂ) * G x v = ((if x = x₀ ∧ v = v₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * G x v - ((if x = x₀ + d v₀ ∧ v = -v₀ then (1 : ℝ) else 0 : ℝ) : ℂ) * G x v := fun x v => by
        simp only [δ]; push_cast; ring
      simp only [this, Finset.sum_sub_distrib]
      rw [p _ _ hv₀, p _ _ (ways_neg _ hv₀), odd]; ring
    rw [t] at z
    show G x₀ v₀ = 0
    linear_combination z
  · intro h δ hδ
    have z : ∑ x, ∑ v ∈ ways, (δ x v : ℂ) * G x v = 0 := Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun v hv => by
      show _ * (((6 * κ * feel d θ x v : ℝ) : ℂ) + Complex.I * flow d η χ θ x v) = 0
      rw [h x v hv, mul_zero]
    have := D δ hδ
    rwa [z, mul_zero] at this

end Closed

/-! ## The charge is kept -/

/-- **Charge is kept, because light is there**: if Maxwell's equation holds on the ways of a site, as much of the electron's current goes out as comes in. Nothing is asked of the electron. -/
theorem charge_kept {κ : ℝ} {θ : S → Way → ℝ} (hθ : Back d θ) {η χ : S → Fin 4 → ℂ} {x : S}
    (h : ∀ v ∈ ways, ((6 * κ * feel d θ x v : ℝ) : ℂ) + Complex.I * flow d η χ θ x v = 0) : ∑ v ∈ ways, flow d η χ θ x v = 0 := by
  have s := Finset.sum_congr rfl h
  rw [Finset.sum_add_distrib, Finset.sum_const_zero, ← Finset.mul_sum] at s
  have z : ∑ v ∈ ways, ((6 * κ * feel d θ x v : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, feel_closed d hθ, mul_zero, Complex.ofReal_zero]
  rw [z, zero_add] at s
  exact (mul_eq_zero.1 s).resolve_left Complex.I_ne_zero

/-- **And because the electron obeys Dirac's equation**, from both sides: the two agree. -/
theorem charge_kept_electron {m : Way → ℂ} {θ : Way → Way → ℝ} {η χ : Way → Fin 4 → ℂ} {x : Way} (hχ : openWilson (fun _ _ => 1) m (fun y v => Complex.exp (Complex.I * θ y v)) χ x = 0)
    (hη : stays (fun _ _ => 1) m x • η x + ∑ v ∈ ways, (1 / 12 * (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * θ (x - v) v))) • (η (x - v) ᵥ* (slash v - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) = 0) :
    ∑ v ∈ ways, flow (AddMonoidHom.id Way) η χ θ x v = 0 := by
  have k := current_kept (ω := fun _ _ => 1) (z := fun y v => Complex.exp (Complex.I * θ y v)) hχ hη
  have a : ∀ y v, hop (AddMonoidHom.id Way) η χ θ y v = sent (fun _ _ => 1) (fun y v => Complex.exp (Complex.I * θ y v)) η χ y v := fun y v => hop_is_sent (AddMonoidHom.id Way) η χ θ y v
  have b : ∑ v ∈ ways, hop (AddMonoidHom.id Way) η χ θ (x + v) (-v) = ∑ v ∈ ways, hop (AddMonoidHom.id Way) η χ θ (x - v) v :=
    Finset.sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => ways_neg v hv) (fun v hv => ways_neg v hv) (fun v _ => neg_neg v) (fun v _ => neg_neg v) fun v _ => by rw [sub_neg_eq_add]
  simp only [flow, AddMonoidHom.id_apply, Finset.sum_sub_distrib]
  rw [b]; simp only [a]; rw [k, sub_self]

end RH.OneLagrangian

#print axioms RH.OneLagrangian.dirac_of_action
#print axioms RH.OneLagrangian.maxwell_of_action
#print axioms RH.OneLagrangian.charge_kept
#print axioms RH.OneLagrangian.charge_kept_electron
#print axioms RH.OneLagrangian.hop_is_open
