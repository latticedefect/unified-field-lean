import Vendor.Whole.Dec29.GhysLink.Sphere

/-!
# The linking number on the sphere is whole, and the same from every viewpoint

Tom, 2026-12-29: "Prove Ghys's step".

* `spin p`: the rotation of the three-sphere (a unit quaternion) that brings the point `p` to the pole.
* **`I_int`**: `I x y` is a whole number for any two closed curves on the sphere that do not meet, also when one runs through the pole. Almost every point is on neither curve; from there it is Gauss's integral in space, and `I` is continuous.
* **`I_view`**: from every point `p` it is the same number. **`I_const`**: it stays the same in a motion without contact.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GhysLink

open Set MeasureTheory Filter Topology Matrix RH.HopfLink

/-- The rotation that brings `p` to the pole. -/
def spin (p x : V4) : V4 := ![p 3 * x 0 + p 2 * x 1 - p 1 * x 2 - p 0 * x 3, -(p 2 * x 0) + p 3 * x 1 + p 0 * x 2 - p 1 * x 3, p 1 * x 0 - p 0 * x 1 + p 3 * x 2 - p 2 * x 3, p 0 * x 0 + p 1 * x 1 + p 2 * x 2 + p 3 * x 3]

theorem spin_unit {p x : V4} (hp : p ⬝ᵥ p = 1) (hx : x ⬝ᵥ x = 1) : spin p x ⬝ᵥ spin p x = 1 := by
  rw [unit_iff] at *
  simp only [spin, cons_val_zero, cons_val_one, cons_val]
  linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * hp + hx

theorem spin_d4 {p : V4} (hp : p ⬝ᵥ p = 1) (x y : V4) : d4 (spin p x) (spin p y) = d4 x y := by
  rw [unit_iff] at hp
  simp only [d4, spin, cons_val_zero, cons_val_one, cons_val]
  linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) * hp

theorem spin_inj {p x y : V4} (hp : p ⬝ᵥ p = 1) (h : spin p x = spin p y) : x = y := by
  by_contra k
  have := d4_pos k
  rw [← spin_d4 hp, h] at this
  simp [d4] at this

theorem spin_self {p : V4} (hp : p ⬝ᵥ p = 1) : spin p p = pole := by
  rw [unit_iff] at hp
  funext i; fin_cases i
  · change p 3 * p 0 + p 2 * p 1 - p 1 * p 2 - p 0 * p 3 = 0; ring
  · change -(p 2 * p 0) + p 3 * p 1 + p 0 * p 2 - p 1 * p 3 = 0; ring
  · change p 1 * p 0 - p 0 * p 1 + p 3 * p 2 - p 2 * p 3 = 0; ring
  · change p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3 = 1; linarith

theorem spin_pole (x : V4) : spin pole x = x := by
  funext i; fin_cases i <;> simp [spin, pole]

theorem spin_eq_pole {p x : V4} (hp : p ⬝ᵥ p = 1) : spin p x = pole ↔ x = p := ⟨fun h => spin_inj hp (h.trans (spin_self hp).symm), fun h => by rw [h, spin_self hp]⟩

theorem spin_cont : Continuous fun q : V4 × V4 => spin q.1 q.2 := continuous_pi fun i => by
  fin_cases i
  · exact (by fun_prop : Continuous fun q : V4 × V4 => q.1 3 * q.2 0 + q.1 2 * q.2 1 - q.1 1 * q.2 2 - q.1 0 * q.2 3)
  · exact (by fun_prop : Continuous fun q : V4 × V4 => -(q.1 2 * q.2 0) + q.1 3 * q.2 1 + q.1 0 * q.2 2 - q.1 1 * q.2 3)
  · exact (by fun_prop : Continuous fun q : V4 × V4 => q.1 1 * q.2 0 - q.1 0 * q.2 1 + q.1 3 * q.2 2 - q.1 2 * q.2 3)
  · exact (by fun_prop : Continuous fun q : V4 × V4 => q.1 0 * q.2 0 + q.1 1 * q.2 1 + q.1 2 * q.2 2 + q.1 3 * q.2 3)

theorem spin_deriv (p : V4) {x : ℝ → V4} {x' : V4} {t : ℝ} (h : HasDerivAt x x' t) : HasDerivAt (fun t => spin p (x t)) (spin p x') t := by
  have c := fun i => hasDerivAt_pi.1 h i
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((((c 0).const_mul (p 3)).add ((c 1).const_mul (p 2))).sub ((c 2).const_mul (p 1))).sub ((c 3).const_mul (p 0))
  · exact ((((c 0).const_mul (p 2)).neg.add ((c 1).const_mul (p 3))).add ((c 2).const_mul (p 0))).sub ((c 3).const_mul (p 1))
  · exact ((((c 0).const_mul (p 1)).sub ((c 1).const_mul (p 0))).add ((c 2).const_mul (p 3))).sub ((c 3).const_mul (p 2))
  · exact ((((c 0).const_mul (p 0)).add ((c 1).const_mul (p 1))).add ((c 2).const_mul (p 2))).add ((c 3).const_mul (p 3))

theorem Loop.spin {x : ℝ → V4} (h : Loop x) {p : V4} (hp : p ⬝ᵥ p = 1) : Loop fun t => spin p (x t) where
  smooth := contDiff_one_iff_deriv.2 ⟨fun t => (spin_deriv p (h.has t)).differentiableAt, by
    rw [show (deriv fun t => GhysLink.spin p (x t)) = fun t => GhysLink.spin p (deriv x t) from funext fun t => (spin_deriv p (h.has t)).deriv]
    exact spin_cont.comp (continuous_const.prodMk (h.smooth.continuous_deriv le_rfl))⟩
  closed t := by rw [h.closed]
  unit t := spin_unit hp (h.unit t)

/-- The three-sphere. -/
abbrev Sph := {p : V4 // p ⬝ᵥ p = 1}

def norm4 (v : V4) : V4 := (√(v ⬝ᵥ v))⁻¹ • v

theorem norm4_unit {v : V4} (h : v ≠ 0) : norm4 v ⬝ᵥ norm4 v = 1 := by
  have p : 0 < v ⬝ᵥ v := by
    have := d4_pos h
    rw [unit_iff]; simpa [d4] using this
  rw [norm4, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']

theorem norm4_of_unit {v : V4} (h : v ⬝ᵥ v = 1) : norm4 v = v := by rw [norm4, h, Real.sqrt_one, inv_one, one_smul]

theorem dot_self_cont : Continuous fun v : V4 => v ⬝ᵥ v := dot_cont.comp (continuous_id.prodMk continuous_id)

theorem norm4_contAt {v : V4} (h : v ≠ 0) : ContinuousAt norm4 v := by
  have p : 0 < v ⬝ᵥ v := by
    have := d4_pos h
    rw [unit_iff]; simpa [d4] using this
  exact ((Real.continuous_sqrt.comp dot_self_cont).continuousAt.inv₀ (Real.sqrt_pos.2 p).ne').smul continuousAt_id

instance : PreconnectedSpace Sph := Subtype.preconnectedSpace (by
  have c : IsPreconnected ({0}ᶜ : Set V4) := (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
  have im : norm4 '' ({0}ᶜ : Set V4) = {p : V4 | p ⬝ᵥ p = 1} := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩; exact norm4_unit hv
    · intro hp
      exact ⟨p, fun h => by have hp' : p ⬝ᵥ p = 1 := hp; rw [mem_singleton_iff.1 h] at hp'; simp at hp', norm4_of_unit hp⟩
  have := c.image norm4 fun v hv => (norm4_contAt hv).continuousWithinAt
  rw [im] at this; exact this)

/-- **Almost every point of the sphere is on neither curve.** -/
theorem free_dense {x y : ℝ → V4} (hx : Loop x) (hy : Loop y) : Dense {p : Sph | (∀ t, x t ≠ p.1) ∧ ∀ u, y u ≠ p.1} := by
  let cone : (ℝ → V4) → ℝ × ℝ → V4 := fun x z => z.2 • x z.1
  have cd : ∀ {x : ℝ → V4}, Loop x → ContDiff ℝ 1 (cone x) := fun h => contDiff_snd.smul (h.smooth.comp contDiff_fst)
  have dm : dimH (range (cone x) ∪ range (cone y)) < Module.finrank ℝ V4 := by
    rw [dimH_union]
    have a := (cd hx).dimH_range_le
    have b := (cd hy).dimH_range_le
    refine lt_of_le_of_lt (max_le a b) ?_
    simp
    norm_num
  have ds := dense_compl_of_dimH_lt_finrank dm
  intro p
  rw [closure_subtype]
  have p0 : p.1 ≠ 0 := fun h => by have := p.2; rw [h] at this; simp at this
  have k := mem_closure_image (norm4_contAt p0) (ds p.1)
  rw [norm4_of_unit p.2] at k
  refine closure_mono ?_ k
  rintro _ ⟨v, hv, rfl⟩
  have nv := not_or.1 hv
  have v0 : v ≠ 0 := fun h => nv.1 ⟨(0, 0), by simp [cone, h]⟩
  have s : √(v ⬝ᵥ v) ≠ 0 := by
    have := d4_pos v0
    have p : 0 < v ⬝ᵥ v := by rw [unit_iff]; simpa [d4] using this
    exact (Real.sqrt_pos.2 p).ne'
  have back : √(v ⬝ᵥ v) • norm4 v = v := by rw [norm4, smul_smul, mul_inv_cancel₀ s, one_smul]
  exact ⟨⟨norm4 v, norm4_unit v0⟩, ⟨fun t h => nv.1 ⟨(t, √(v ⬝ᵥ v)), by simp only [cone]; rw [h]; exact back⟩, fun u h => nv.2 ⟨(u, √(v ⬝ᵥ v)), by simp only [cone]; rw [h]; exact back⟩⟩, rfl⟩

section
variable {x y : ℝ → V4} (hx : Loop x) (hy : Loop y) (d : ∀ t u, x t ≠ y u)
include hx hy d

theorem view_cont : Continuous fun p : Sph => I (fun t => spin p.1 (x t)) (fun u => spin p.1 (y u)) := by
  have c : ∀ {x : ℝ → V4}, Loop x → Continuous fun q : Sph × ℝ => spin q.1.1 (x q.2) := fun h => spin_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk (h.smooth.continuous.comp continuous_snd))
  have c' : ∀ {x : ℝ → V4}, Loop x → Continuous fun q : Sph × ℝ => deriv (fun t => spin q.1.1 (x t)) q.2 := fun {x} h => by
    rw [show (fun q : Sph × ℝ => deriv (fun t => spin q.1.1 (x t)) q.2) = fun q : Sph × ℝ => spin q.1.1 (deriv x q.2) from funext fun q => (spin_deriv q.1.1 (h.has q.2)).deriv]
    exact spin_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk ((h.smooth.continuous_deriv le_rfl).comp continuous_snd))
  exact continuous_iff_continuousAt.2 fun p₀ => I_contAt (X := fun p : Sph => fun t => spin p.1 (x t)) (Y := fun p : Sph => fun t => spin p.1 (y t)) (fun p => hx.spin p.2) (fun p => hy.spin p.2) (c hx) (c' hx) (c hy) (c' hy)
    (fun p t u h => d t u (spin_inj p.2 h)) p₀

theorem view_int (p : Sph) : ∃ k : ℤ, I (fun t => spin p.1 (x t)) (fun u => spin p.1 (y u)) = k := by
  have cl : IsClosed {p : Sph | I (fun t => spin p.1 (x t)) (fun u => spin p.1 (y u)) ∈ range ((↑) : ℤ → ℝ)} := Int.isClosedEmbedding_coe_real.isClosed_range.preimage (view_cont hx hy d)
  have sub : {p : Sph | (∀ t, x t ≠ p.1) ∧ ∀ u, y u ≠ p.1} ⊆ {p : Sph | I (fun t => spin p.1 (x t)) (fun u => spin p.1 (y u)) ∈ range ((↑) : ℤ → ℝ)} := fun q hq => by
    obtain ⟨k, hk⟩ := I_whole₀ (hx.spin q.2) (hy.spin q.2) (fun t u h => d t u (spin_inj q.2 h)) (fun t h => hq.1 t ((spin_eq_pole q.2).1 h)) (fun u h => hq.2 u ((spin_eq_pole q.2).1 h))
    exact ⟨k, hk.symm⟩
  obtain ⟨k, hk⟩ := closure_minimal sub cl (free_dense hx hy p)
  exact ⟨k, hk.symm⟩

/-- **From every point of the sphere the linking number is the same.** -/
theorem I_view (p : Sph) : I (fun t => spin p.1 (x t)) (fun u => spin p.1 (y u)) = I x y := by
  have := const_of_whole (view_cont hx hy d) (view_int hx hy d) p ⟨pole, pole_unit⟩
  simpa only [spin_pole] using this

/-- **It is a whole number**, also when a curve runs through the pole. -/
theorem I_int : ∃ k : ℤ, I x y = k := by
  have := view_int hx hy d ⟨pole, pole_unit⟩
  simpa only [spin_pole] using this
end

/-- **It stays the same in a motion without contact.** -/
theorem I_const {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [PreconnectedSpace P] {X Y : P → ℝ → V4} (hX : ∀ p, Loop (X p)) (hY : ∀ p, Loop (Y p)) (cX : Continuous fun q : P × ℝ => X q.1 q.2)
    (cX' : Continuous fun q : P × ℝ => deriv (X q.1) q.2) (cY : Continuous fun q : P × ℝ => Y q.1 q.2) (cY' : Continuous fun q : P × ℝ => deriv (Y q.1) q.2) (d : ∀ p t u, X p t ≠ Y p u) (p q : P) : I (X p) (Y p) = I (X q) (Y q) :=
  const_of_whole (continuous_iff_continuousAt.2 (I_contAt hX hY cX cX' cY cY' d)) (fun p => I_int (hX p) (hY p) (d p)) p q

end RH.GhysLink
