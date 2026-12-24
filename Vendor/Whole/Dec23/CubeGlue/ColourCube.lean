import Vendor.Whole.Dec23.CubeGlue.Colour

/-!
# The colour flux through a cube of the 4D lattice

On the periodic lattice `(ℤ/L)⁴` with `SU(N)` links and Haar measure `StatementsV3.latticeHaar N L`, `χ_r` of the holonomy of a face is the colour flux `r`
through it; `χ_r` of the inverse holonomy is the same flux through the face read the other way round. `F : ι → Flux N` is any family of pairwise
inequivalent fluxes, for `SU(3)` the family `1, 3, 3̄` of `RH.ColourGlue.colours`.

* `merge`: two faces that share a link, read consistently, carry the same flux when it is integrated, and become one face.
* **`cap_up`, `cap_down`**: integrating the four links round one face of a cube glues that face and the four sides onto the opposite one.
* **`cube_colour`**: read outwards all round, the six faces of a cube carry one colour flux `r`, with weight `1/(dim r)⁴`; any other six from the family
  integrate to zero. `colour_cube`: for `SU(3)`, `1/81` for the colours `3` and `3̄`, `1` for no flux, and zero when the faces do not agree.
* **`four_cubes`**: four cubes meet at a face in four dimensions, and their fluxes combine there. **`three_cubes_baryon`**: three cubes of `SU(3)` with
  one unit of colour each can end on a common face that carries nothing, with weight `1/81³`.

Why it is here: it is `RH.CubeGlue.cube_flux` for the colour group. The flux has a direction, and what closes at a shared face is three equal colours, which
`SU(2)` does not have.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourGlue

open MeasureTheory StatementsV3 RH.CubeGlue

variable {N L : ℕ} [NeZero L] {ι : Type*} [DecidableEq ι] {F : ι → Flux N}

/-- Pairwise inequivalent fluxes. -/
def Family (F : ι → Flux N) : Prop := ∀ a b, a ≠ b → Apart (F a) (F b)

theorem glue_link (hF : Family F) (a b : ι) (A B : SUN N) :
    ∫ g, (F a).char (g * A) * (F b).char (g⁻¹ * B) ∂sunHaar N = if a = b then (F b).char (B * A) / (F b).dim else 0 := by
  split_ifs with h
  · subst h; exact glue_same _ A B
  · exact glue_apart (hF a b h) A B

/-- **Two faces that share the link `l` become one**, with one flux. -/
theorem merge (hF : Family F) (l : Link L) {A B : LatticeConfig N L → SUN N} {R : LatticeConfig N L → ℂ} (hA : Continuous A) (hB : Continuous B)
    (hR : Continuous R) (fA : Free l A) (fB : Free l B) (fR : Free l R) (a b : ι) :
    ∫ U, (F a).char (U l.1 l.2 * A U) * (F b).char ((U l.1 l.2)⁻¹ * B U) * R U ∂latticeHaar N L
      = if a = b then (∫ U, (F b).char (B U * A U) * R U ∂latticeHaar N L) / (F b).dim else 0 := by
  have hl := continuous_link (N := N) (L := L) l.1 l.2
  rw [link_average l (F := fun U => (F a).char (U l.1 l.2 * A U) * (F b).char ((U l.1 l.2)⁻¹ * B U) * R U)
    ((((F a).continuous_char.comp (hl.mul hA)).mul ((F b).continuous_char.comp (hl.inv.mul hB))).mul hR)]
  simp only [setLink_self, fA _ _, fB _ _, fR _ _, integral_mul_const, glue_link hF]
  split_ifs with h
  · rw [← integral_div]; exact integral_congr_ae (ae_of_all _ fun U => by simp only; ring)
  · simp

/-- **Five faces of a cube glue onto the sixth.** The links `t₁, …, t₄` go round one face; `X_i` is the rest of the side at `t_i`. The sides at `t₃` and
`t₄` are read the other way round. -/
theorem cap (hF : Family F) {t₁ t₂ t₃ t₄ : Link L} (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h14 : t₁ ≠ t₄) (h23 : t₂ ≠ t₃) (h24 : t₂ ≠ t₄) (h34 : t₃ ≠ t₄)
    {X₁ X₂ X₃ X₄ : LatticeConfig N L → SUN N} {G : LatticeConfig N L → ℂ} (c₁ : Continuous X₁) (c₂ : Continuous X₂) (c₃ : Continuous X₃)
    (c₄ : Continuous X₄) (cG : Continuous G) (f : ∀ t ∈ [t₁, t₂, t₃, t₄], Free t X₁ ∧ Free t X₂ ∧ Free t X₃ ∧ Free t X₄ ∧ Free t G)
    (a a₁ a₂ a₃ a₄ : ι) :
    ∫ U, (F a).char (U t₁.1 t₁.2 * U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹) * ((F a₁).char ((U t₁.1 t₁.2)⁻¹ * X₁ U)
        * ((F a₂).char ((U t₂.1 t₂.2)⁻¹ * X₂ U) * ((F a₃).char (U t₃.1 t₃.2 * (X₃ U)⁻¹) * ((F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U)))) ∂latticeHaar N L
      = if a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄ then
          (∫ U, (F a).char (X₁ U * X₂ U * (X₃ U)⁻¹ * (X₄ U)⁻¹) * G U ∂latticeHaar N L) / ((F a).dim : ℂ) ^ 4 else 0 := by
  obtain ⟨f11, f12, f13, f14, f1G⟩ := f t₁ (by simp)
  obtain ⟨f21, f22, f23, f24, f2G⟩ := f t₂ (by simp)
  obtain ⟨f31, f32, f33, f34, f3G⟩ := f t₃ (by simp)
  obtain ⟨f41, f42, f43, f44, f4G⟩ := f t₄ (by simp)
  have l1 := continuous_link (N := N) (L := L) t₁.1 t₁.2
  have l2 := continuous_link (N := N) (L := L) t₂.1 t₂.2
  have l3 := continuous_link (N := N) (L := L) t₃.1 t₃.2
  have l4 := continuous_link (N := N) (L := L) t₄.1 t₄.2
  have fr : ∀ {s t : Link L}, s ≠ t → Free t fun U : LatticeConfig N L => U s.1 s.2 := fun h => Free.link h
  have cc := fun a => (F a).continuous_char
  have s4 : Continuous fun U : LatticeConfig N L => (F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U := ((cc a₄).comp (l4.mul c₄.inv)).mul cG
  have s3 : Continuous fun U : LatticeConfig N L => (F a₃).char (U t₃.1 t₃.2 * (X₃ U)⁻¹) * ((F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U) :=
    ((cc a₃).comp (l3.mul c₃.inv)).mul s4
  have s2 : Continuous fun U : LatticeConfig N L => (F a₂).char ((U t₂.1 t₂.2)⁻¹ * X₂ U) * ((F a₃).char (U t₃.1 t₃.2 * (X₃ U)⁻¹) *
      ((F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U)) := ((cc a₂).comp (l2.inv.mul c₂)).mul s3
  -- the four links, one after another
  have m1 := merge hF t₁ (A := fun U => U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹) (B := X₁) ((l2.mul l3.inv).mul l4.inv) c₁ s2
    (((fr h12.symm).mul (fr h13.symm).inv).mul (fr h14.symm).inv) f11
    ((((fr h12.symm).inv.mul f12).comp (F a₂).char).mul ((((fr h13.symm).mul f13.inv).comp (F a₃).char).mul ((((fr h14.symm).mul f14.inv).comp (F a₄).char).mul f1G))) a a₁
  have m2 := merge hF t₂ (A := fun U => (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹ * X₁ U) (B := X₂) ((l3.inv.mul l4.inv).mul c₁) c₂ s3
    (((fr h23.symm).inv.mul (fr h24.symm).inv).mul f21) f22
    ((((fr h23.symm).mul f23.inv).comp (F a₃).char).mul ((((fr h24.symm).mul f24.inv).comp (F a₄).char).mul f2G)) a a₂
  have m3 := merge hF t₃ (A := fun U => (X₃ U)⁻¹) (B := fun U => (U t₄.1 t₄.2)⁻¹ * X₁ U * X₂ U) c₃.inv ((l4.inv.mul c₁).mul c₂) s4
    f33.inv (((fr h34.symm).inv.mul f31).mul f32) ((((fr h34.symm).mul f34.inv).comp (F a₄).char).mul f3G) a₃ a
  have m4 := merge hF t₄ (A := fun U => (X₄ U)⁻¹) (B := fun U => X₁ U * X₂ U * (X₃ U)⁻¹) c₄.inv ((c₁.mul c₂).mul c₃.inv) cG
    f44.inv ((f41.mul f42).mul f43.inv) f4G a₄ a
  have i1 : ∀ U : LatticeConfig N L, (F a).char (U t₁.1 t₁.2 * U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹)
      = (F a).char (U t₁.1 t₁.2 * (U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹)) := fun U => by congr 1; group
  have i2 : ∀ U : LatticeConfig N L, (F a).char (X₁ U * (U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹))
      = (F a).char (U t₂.1 t₂.2 * ((U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹ * X₁ U)) := fun U => by rw [Flux.char_mul_comm]; congr 1; group
  have i3 : ∀ U : LatticeConfig N L, (F a).char (X₂ U * ((U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹ * X₁ U))
      = (F a).char ((U t₃.1 t₃.2)⁻¹ * ((U t₄.1 t₄.2)⁻¹ * X₁ U * X₂ U)) := fun U => by rw [Flux.char_mul_comm]; congr 1; group
  have i4 : ∀ U : LatticeConfig N L, (F a).char ((U t₄.1 t₄.2)⁻¹ * X₁ U * X₂ U * (X₃ U)⁻¹)
      = (F a).char ((U t₄.1 t₄.2)⁻¹ * (X₁ U * X₂ U * (X₃ U)⁻¹)) := fun U => by congr 1; group
  have M1 : ∫ U, (F a).char (U t₁.1 t₁.2 * U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹) * ((F a₁).char ((U t₁.1 t₁.2)⁻¹ * X₁ U)
        * ((F a₂).char ((U t₂.1 t₂.2)⁻¹ * X₂ U) * ((F a₃).char (U t₃.1 t₃.2 * (X₃ U)⁻¹) * ((F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U)))) ∂latticeHaar N L
      = if a = a₁ then (∫ U, (F a₁).char (X₁ U * (U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹)) * ((F a₂).char ((U t₂.1 t₂.2)⁻¹ * X₂ U)
        * ((F a₃).char (U t₃.1 t₃.2 * (X₃ U)⁻¹) * ((F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U))) ∂latticeHaar N L) / (F a₁).dim else 0 := by
    rw [← m1]; exact integral_congr_ae (ae_of_all _ fun U => by simp only [i1]; ring)
  rw [M1]
  by_cases h1 : a = a₁
  swap
  · rw [if_neg h1, if_neg fun h => h1 h.1]
  subst h1
  have M2 : ∫ U, (F a).char (X₁ U * (U t₂.1 t₂.2 * (U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹)) * ((F a₂).char ((U t₂.1 t₂.2)⁻¹ * X₂ U)
        * ((F a₃).char (U t₃.1 t₃.2 * (X₃ U)⁻¹) * ((F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U))) ∂latticeHaar N L
      = if a = a₂ then (∫ U, (F a₂).char (X₂ U * ((U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹ * X₁ U)) * ((F a₃).char (U t₃.1 t₃.2 * (X₃ U)⁻¹)
        * ((F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U)) ∂latticeHaar N L) / (F a₂).dim else 0 := by
    rw [← m2]; exact integral_congr_ae (ae_of_all _ fun U => by simp only [i2]; ring)
  rw [if_pos rfl, M2]
  by_cases h2 : a = a₂
  swap
  · rw [if_neg h2, if_neg fun h => h2 h.2.1, zero_div]
  subst h2
  have M3 : ∫ U, (F a).char (X₂ U * ((U t₃.1 t₃.2)⁻¹ * (U t₄.1 t₄.2)⁻¹ * X₁ U)) * ((F a₃).char (U t₃.1 t₃.2 * (X₃ U)⁻¹)
        * ((F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U)) ∂latticeHaar N L
      = if a₃ = a then (∫ U, (F a).char ((U t₄.1 t₄.2)⁻¹ * X₁ U * X₂ U * (X₃ U)⁻¹) * ((F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U) ∂latticeHaar N L)
        / (F a).dim else 0 := by
    rw [← m3]; exact integral_congr_ae (ae_of_all _ fun U => by simp only [i3]; ring)
  rw [if_pos rfl, M3]
  by_cases h3 : a = a₃
  swap
  · rw [if_neg (Ne.symm h3), if_neg fun h => h3 h.2.2.1, zero_div, zero_div]
  subst h3
  have M4 : ∫ U, (F a).char ((U t₄.1 t₄.2)⁻¹ * X₁ U * X₂ U * (X₃ U)⁻¹) * ((F a₄).char (U t₄.1 t₄.2 * (X₄ U)⁻¹) * G U) ∂latticeHaar N L
      = if a₄ = a then (∫ U, (F a).char (X₁ U * X₂ U * (X₃ U)⁻¹ * (X₄ U)⁻¹) * G U ∂latticeHaar N L) / (F a).dim else 0 := by
    rw [← m4]; exact integral_congr_ae (ae_of_all _ fun U => by simp only [i4]; ring)
  rw [if_pos rfl, M4]
  by_cases h4 : a = a₄
  · rw [if_pos h4.symm, if_pos ⟨rfl, rfl, rfl, h4⟩, div_div, div_div, div_div]; congr 1; ring
  · rw [if_neg (Ne.symm h4), if_neg fun h => h4 h.2.2.2, zero_div, zero_div, zero_div]

/-! ## The cube -/

section Cube

variable {μ ν ρ : Fin 4}

/-- **The top of a cube glues onto its bottom.** Integrating the four links of the face `(x + e_ρ; μ, ν)`: the top and the four sides carry one
flux `a`, and become `χ_a` of the bottom `(x; μ, ν)` over `(dim a)⁴`. Two of the sides are read the other way round. -/
theorem cap_up (hF : Family F) (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) {G : LatticeConfig N L → ℂ} (cG : Continuous G)
    (hG : LevelFree ρ (x ρ + 1) G) (a a₁ a₂ a₃ a₄ : ι) :
    ∫ U, (F a).char (plaquetteHolonomy U (latticeShift x ρ) μ ν) * ((F a₁).char (plaquetteHolonomy U x μ ρ) * ((F a₂).char (plaquetteHolonomy U (latticeShift x μ) ν ρ)
        * ((F a₃).char (plaquetteHolonomy U (latticeShift x ν) μ ρ)⁻¹ * ((F a₄).char (plaquetteHolonomy U x ν ρ)⁻¹ * G U)))) ∂latticeHaar N L
      = if a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄ then (∫ U, (F a).char (plaquetteHolonomy U x μ ν) * G U ∂latticeHaar N L) / ((F a).dim : ℂ) ^ 4 else 0 := by
  have h1 : x ρ ≠ x ρ + 1 := fun h => one_ne hL (by simpa using h)
  have hxμ : latticeShift x μ ρ = x ρ := shift_of_ne x hμ.symm
  have hxν : latticeShift x ν ρ = x ρ := shift_of_ne x hν.symm
  have hu := shift_self x ρ
  have L1 : LevelFree (N := N) (L := L) ρ (x ρ + 1) fun U => (U x ρ)⁻¹ * U x μ * U (latticeShift x μ) ρ :=
    ((levelFree_vert x).inv.mul (levelFree_low μ h1)).mul (levelFree_vert _)
  have L2 : LevelFree (N := N) (L := L) ρ (x ρ + 1) fun U => (U (latticeShift x μ) ρ)⁻¹ * U (latticeShift x μ) ν * U (latticeShift (latticeShift x μ) ν) ρ :=
    ((levelFree_vert _).inv.mul (levelFree_low ν (by rwa [hxμ]))).mul (levelFree_vert _)
  have L3 : LevelFree (N := N) (L := L) ρ (x ρ + 1) fun U => (U (latticeShift x ν) ρ)⁻¹ * U (latticeShift x ν) μ * U (latticeShift (latticeShift x ν) μ) ρ :=
    ((levelFree_vert _).inv.mul (levelFree_low μ (by rwa [hxν]))).mul (levelFree_vert _)
  have L4 : LevelFree (N := N) (L := L) ρ (x ρ + 1) fun U => (U x ρ)⁻¹ * U x ν * U (latticeShift x ν) ρ :=
    ((levelFree_vert x).inv.mul (levelFree_low ν h1)).mul (levelFree_vert _)
  have cl := continuous_link (N := N) (L := L)
  have key := cap hF (t₁ := (latticeShift x ρ, μ)) (t₂ := (latticeShift (latticeShift x ρ) μ, ν)) (t₃ := (latticeShift (latticeShift x ρ) ν, μ))
    (t₄ := (latticeShift x ρ, ν)) (X₁ := fun U => (U x ρ)⁻¹ * U x μ * U (latticeShift x μ) ρ)
    (X₂ := fun U => (U (latticeShift x μ) ρ)⁻¹ * U (latticeShift x μ) ν * U (latticeShift (latticeShift x μ) ν) ρ)
    (X₃ := fun U => (U (latticeShift x ν) ρ)⁻¹ * U (latticeShift x ν) μ * U (latticeShift (latticeShift x ν) μ) ρ)
    (X₄ := fun U => (U x ρ)⁻¹ * U x ν * U (latticeShift x ν) ρ) (fun e => hμν (congrArg Prod.snd e)) (fun e => shift_ne hL _ ν (congrArg Prod.fst e).symm)
    (fun e => hμν (congrArg Prod.snd e)) (fun e => hμν (congrArg Prod.snd e).symm) (fun e => shift_ne hL _ μ (congrArg Prod.fst e))
    (fun e => hμν (congrArg Prod.snd e)) (((cl x ρ).inv.mul (cl x μ)).mul (cl _ ρ)) (((cl _ ρ).inv.mul (cl _ ν)).mul (cl _ ρ))
    (((cl _ ρ).inv.mul (cl _ μ)).mul (cl _ ρ)) (((cl x ρ).inv.mul (cl x ν)).mul (cl _ ρ)) cG (fun t ht => by
      have ht' : t.1 ρ = x ρ + 1 ∧ t.2 ≠ ρ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨hu, hμ⟩
        · exact ⟨(shift_of_ne _ hμ.symm).trans hu, hν⟩
        · exact ⟨(shift_of_ne _ hν.symm).trans hu, hμ⟩
        · exact ⟨hu, hν⟩
      exact ⟨L1 t ht'.1 ht'.2, L2 t ht'.1 ht'.2, L3 t ht'.1 ht'.2, L4 t ht'.1 ht'.2, hG t ht'.1 ht'.2⟩) a a₁ a₂ a₃ a₄
  have side : ∀ (k : ι) (A B C D : SUN N), (F k).char (A * B * C⁻¹ * D⁻¹) = (F k).char (C⁻¹ * (D⁻¹ * A * B)) := fun k A B C D => by
    rw [mul_assoc (A * B), Flux.char_mul_comm]; congr 1; group
  have back : ∀ (k : ι) (A B C D : SUN N), (F k).char (A * B * C⁻¹ * D⁻¹)⁻¹ = (F k).char (C * (D⁻¹ * A * B)⁻¹) := fun k A B C D => by
    rw [show (A * B * C⁻¹ * D⁻¹)⁻¹ = D * (C * B⁻¹ * A⁻¹) by group, Flux.char_mul_comm]; congr 1; group
  have base : ∀ U : LatticeConfig N L, (F a).char ((U x ρ)⁻¹ * U x μ * U (latticeShift x μ) ρ * ((U (latticeShift x μ) ρ)⁻¹ * U (latticeShift x μ) ν
      * U (latticeShift (latticeShift x μ) ν) ρ) * ((U (latticeShift x ν) ρ)⁻¹ * U (latticeShift x ν) μ * U (latticeShift (latticeShift x ν) μ) ρ)⁻¹
      * ((U x ρ)⁻¹ * U x ν * U (latticeShift x ν) ρ)⁻¹) = (F a).char (plaquetteHolonomy U x μ ν) := fun U => by
    rw [shift_comm x ν μ, ← Flux.char_conj (F a) (U x ρ)⁻¹ (plaquetteHolonomy U x μ ν), plaquetteHolonomy]; congr 1; group
  simp only [base] at key
  rw [← key]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [plaquetteHolonomy, side a₁, side a₂, back a₃, back a₄, shift_comm x μ ρ, shift_comm x ν ρ]

/-- **The bottom of a cube glues onto its top.** Integrating the four links of the face `(x; μ, ν)`. -/
theorem cap_down (hF : Family F) (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) {G : LatticeConfig N L → ℂ} (cG : Continuous G)
    (hG : LevelFree ρ (x ρ) G) (a a₁ a₂ a₃ a₄ : ι) :
    ∫ U, (F a).char (plaquetteHolonomy U x μ ν) * ((F a₁).char (plaquetteHolonomy U x μ ρ)⁻¹ * ((F a₂).char (plaquetteHolonomy U (latticeShift x μ) ν ρ)⁻¹
        * ((F a₃).char (plaquetteHolonomy U (latticeShift x ν) μ ρ) * ((F a₄).char (plaquetteHolonomy U x ν ρ) * G U)))) ∂latticeHaar N L
      = if a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄ then
          (∫ U, (F a).char (plaquetteHolonomy U (latticeShift x ρ) μ ν) * G U ∂latticeHaar N L) / ((F a).dim : ℂ) ^ 4 else 0 := by
  have h1 : x ρ + 1 ≠ x ρ := fun h => one_ne hL (by simpa using h)
  have hxμ : latticeShift x μ ρ = x ρ := shift_of_ne x hμ.symm
  have hxν : latticeShift x ν ρ = x ρ := shift_of_ne x hν.symm
  have hu := shift_self x ρ
  have L1 : LevelFree (N := N) (L := L) ρ (x ρ) fun U => U x ρ * U (latticeShift x ρ) μ * (U (latticeShift x μ) ρ)⁻¹ :=
    ((levelFree_vert x).mul (levelFree_low μ (by rwa [hu]))).mul (levelFree_vert _).inv
  have L2 : LevelFree (N := N) (L := L) ρ (x ρ) fun U => U (latticeShift x μ) ρ * U (latticeShift (latticeShift x μ) ρ) ν * (U (latticeShift (latticeShift x μ) ν) ρ)⁻¹ :=
    ((levelFree_vert _).mul (levelFree_low ν (by rwa [shift_self, hxμ]))).mul (levelFree_vert _).inv
  have L3 : LevelFree (N := N) (L := L) ρ (x ρ) fun U => U (latticeShift x ν) ρ * U (latticeShift (latticeShift x ν) ρ) μ * (U (latticeShift (latticeShift x ν) μ) ρ)⁻¹ :=
    ((levelFree_vert _).mul (levelFree_low μ (by rwa [shift_self, hxν]))).mul (levelFree_vert _).inv
  have L4 : LevelFree (N := N) (L := L) ρ (x ρ) fun U => U x ρ * U (latticeShift x ρ) ν * (U (latticeShift x ν) ρ)⁻¹ :=
    ((levelFree_vert x).mul (levelFree_low ν (by rwa [hu]))).mul (levelFree_vert _).inv
  have cl := continuous_link (N := N) (L := L)
  have key := cap hF (t₁ := (x, μ)) (t₂ := (latticeShift x μ, ν)) (t₃ := (latticeShift x ν, μ)) (t₄ := (x, ν))
    (X₁ := fun U => U x ρ * U (latticeShift x ρ) μ * (U (latticeShift x μ) ρ)⁻¹)
    (X₂ := fun U => U (latticeShift x μ) ρ * U (latticeShift (latticeShift x μ) ρ) ν * (U (latticeShift (latticeShift x μ) ν) ρ)⁻¹)
    (X₃ := fun U => U (latticeShift x ν) ρ * U (latticeShift (latticeShift x ν) ρ) μ * (U (latticeShift (latticeShift x ν) μ) ρ)⁻¹)
    (X₄ := fun U => U x ρ * U (latticeShift x ρ) ν * (U (latticeShift x ν) ρ)⁻¹)
    (fun e => hμν (congrArg Prod.snd e)) (fun e => shift_ne hL _ ν (congrArg Prod.fst e).symm)
    (fun e => hμν (congrArg Prod.snd e)) (fun e => hμν (congrArg Prod.snd e).symm) (fun e => shift_ne hL _ μ (congrArg Prod.fst e))
    (fun e => hμν (congrArg Prod.snd e)) (((cl x ρ).mul (cl _ μ)).mul (cl _ ρ).inv) (((cl _ ρ).mul (cl _ ν)).mul (cl _ ρ).inv)
    (((cl _ ρ).mul (cl _ μ)).mul (cl _ ρ).inv) (((cl x ρ).mul (cl _ ν)).mul (cl _ ρ).inv) cG (fun t ht => by
      have ht' : t.1 ρ = x ρ ∧ t.2 ≠ ρ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨rfl, hμ⟩
        · exact ⟨hxμ, hν⟩
        · exact ⟨hxν, hμ⟩
        · exact ⟨rfl, hν⟩
      exact ⟨L1 t ht'.1 ht'.2, L2 t ht'.1 ht'.2, L3 t ht'.1 ht'.2, L4 t ht'.1 ht'.2, hG t ht'.1 ht'.2⟩) a a₁ a₂ a₃ a₄
  have side : ∀ (k : ι) (A B C D : SUN N), (F k).char (A * B * C⁻¹ * D⁻¹) = (F k).char (A * (D * C * B⁻¹)⁻¹) := fun k A B C D => by congr 1; group
  have back : ∀ (k : ι) (A B C D : SUN N), (F k).char (A * B * C⁻¹ * D⁻¹)⁻¹ = (F k).char (A⁻¹ * (D * C * B⁻¹)) := fun k A B C D => by
    rw [show (A * B * C⁻¹ * D⁻¹)⁻¹ = D * C * B⁻¹ * A⁻¹ by group, Flux.char_mul_comm]
  have base : ∀ U : LatticeConfig N L, (F a).char (U x ρ * U (latticeShift x ρ) μ * (U (latticeShift x μ) ρ)⁻¹ * (U (latticeShift x μ) ρ
      * U (latticeShift (latticeShift x μ) ρ) ν * (U (latticeShift (latticeShift x μ) ν) ρ)⁻¹) * (U (latticeShift x ν) ρ
      * U (latticeShift (latticeShift x ν) ρ) μ * (U (latticeShift (latticeShift x ν) μ) ρ)⁻¹)⁻¹ * (U x ρ * U (latticeShift x ρ) ν
      * (U (latticeShift x ν) ρ)⁻¹)⁻¹) = (F a).char (plaquetteHolonomy U (latticeShift x ρ) μ ν) := fun U => by
    rw [shift_comm x ν μ, ← Flux.char_conj (F a) (U x ρ) (plaquetteHolonomy U (latticeShift x ρ) μ ν), plaquetteHolonomy, shift_comm x ρ μ, shift_comm x ρ ν]
    congr 1; group
  simp only [base] at key
  rw [← key]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [plaquetteHolonomy, back a₁, back a₂, side a₃, side a₄]

/-- **The holonomy of one face is Haar distributed.** -/
theorem face_haar (hL : 2 ≤ L) (hμν : μ ≠ ν) (x : LatticeSite L) {f : SUN N → ℂ} (hf : Continuous f) :
    ∫ U, f (plaquetteHolonomy U x μ ν) ∂latticeHaar N L = ∫ g, f g ∂sunHaar N := by
  rw [link_average (x, μ) (F := fun U => f (plaquetteHolonomy U x μ ν)) (hf.comp (continuous_hol x μ ν))]
  have h : ∀ (U : LatticeConfig N L) (g : SUN N), plaquetteHolonomy (setLink U (x, μ) g) x μ ν
      = g * (U (latticeShift x μ) ν * (U (latticeShift x ν) μ)⁻¹ * (U x ν)⁻¹) := fun U g => by
    rw [plaquetteHolonomy, setLink_self U (x, μ) g, setLink_ne U g fun e => hμν (congrArg Prod.snd e).symm,
      setLink_ne U g fun e => shift_ne hL x ν (congrArg Prod.fst e), setLink_ne U g fun e => hμν (congrArg Prod.snd e).symm]
    group
  simp only [h, integral_mul_right_eq_self (μ := sunHaar N) f, integral_const, probReal_univ, one_smul]

omit [NeZero L] in
/-- **Orthogonality on one face.** -/
theorem orthogonal (hF : Family F) (a c : ι) : ∫ g, (F a).char g * (F c).char g⁻¹ ∂sunHaar N = if a = c then 1 else 0 := by
  have h := glue_link hF a c 1 1
  simp only [mul_one, Flux.char_one, div_self (F c).dim_ne] at h
  exact h

/-- **The six faces of a cube carry one colour flux.** Read outwards all round, the integral over all links of the characters of the six faces is
`1/(dim a)⁴` when the six fluxes are equal to `a`, and zero otherwise. -/
theorem cube_colour (hF : Family F) (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) (a a₁ a₂ a₃ a₄ c : ι) :
    ∫ U, (F a).char (plaquetteHolonomy U (latticeShift x ρ) μ ν) * ((F a₁).char (plaquetteHolonomy U x μ ρ)
        * ((F a₂).char (plaquetteHolonomy U (latticeShift x μ) ν ρ) * ((F a₃).char (plaquetteHolonomy U (latticeShift x ν) μ ρ)⁻¹
          * ((F a₄).char (plaquetteHolonomy U x ν ρ)⁻¹ * (F c).char (plaquetteHolonomy U x μ ν)⁻¹)))) ∂latticeHaar N L
      = if (a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄) ∧ a = c then 1 / ((F a).dim : ℂ) ^ 4 else 0 := by
  have h1 : x ρ ≠ x ρ + 1 := fun h => one_ne hL (by simpa using h)
  rw [cap_up hF hL hμν hμ hν x (G := fun U => (F c).char (plaquetteHolonomy U x μ ν)⁻¹) ((F c).continuous_char.comp (continuous_hol x μ ν).inv)
    ((levelFree_perp hμ hν h1).inv.comp (F c).char) a a₁ a₂ a₃ a₄,
    face_haar hL hμν x (f := fun g => (F a).char g * (F c).char g⁻¹) ((F a).continuous_char.mul ((F c).continuous_char.comp continuous_inv)),
    orthogonal hF]
  by_cases h : a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄
  · rw [if_pos h]
    by_cases h' : a = c
    · rw [if_pos h', if_pos ⟨h, h'⟩]
    · rw [if_neg h', if_neg fun e => h' e.2, zero_div]
  · rw [if_neg h, if_neg fun e => h e.1]

/-- **The cube in the colour group.** With no flux (`0`), colour (`1`) or anticolour (`2`) on each face of a cube of the 4D `SU(3)` lattice, read
outwards all round: `1` for no flux, `1/81` for one unit of colour or of anticolour all round, zero otherwise. -/
theorem colour_cube (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) (a a₁ a₂ a₃ a₄ c : Fin 3) :
    ∫ U, (colours a).char (plaquetteHolonomy U (latticeShift x ρ) μ ν) * ((colours a₁).char (plaquetteHolonomy U x μ ρ)
        * ((colours a₂).char (plaquetteHolonomy U (latticeShift x μ) ν ρ) * ((colours a₃).char (plaquetteHolonomy U (latticeShift x ν) μ ρ)⁻¹
          * ((colours a₄).char (plaquetteHolonomy U x ν ρ)⁻¹ * (colours c).char (plaquetteHolonomy U x μ ν)⁻¹)))) ∂latticeHaar 3 L
      = if (a = a₁ ∧ a = a₂ ∧ a = a₃ ∧ a = a₄) ∧ a = c then (if a = 0 then 1 else 1 / 81) else 0 := by
  rw [cube_colour colours_apart hL hμν hμ hν x]
  refine if_congr Iff.rfl ?_ rfl
  fin_cases a
  · show 1 / ((1 : ℕ) : ℂ) ^ 4 = _; norm_num
  · show 1 / ((3 : ℕ) : ℂ) ^ 4 = _; norm_num
  · show 1 / ((3 : ℕ) : ℂ) ^ 4 = _; norm_num

/-! ## Cubes that share a face -/

/-- Flux `r` on the five faces of the cube above `(x; μ, ν)` in the direction `ρ`, other than `(x; μ, ν)`. -/
def tentUp (r : Flux N) (x : LatticeSite L) (μ ν ρ : Fin 4) (U : LatticeConfig N L) : ℂ :=
  r.char (plaquetteHolonomy U (latticeShift x ρ) μ ν) * (r.char (plaquetteHolonomy U x μ ρ) * (r.char (plaquetteHolonomy U (latticeShift x μ) ν ρ)
    * (r.char (plaquetteHolonomy U (latticeShift x ν) μ ρ)⁻¹ * r.char (plaquetteHolonomy U x ν ρ)⁻¹)))

/-- Flux `r` on the five faces of the cube below `(y + e_ρ; μ, ν)`, other than `(y + e_ρ; μ, ν)`. -/
def tentDown (r : Flux N) (y : LatticeSite L) (μ ν ρ : Fin 4) (U : LatticeConfig N L) : ℂ :=
  r.char (plaquetteHolonomy U y μ ν) * (r.char (plaquetteHolonomy U y μ ρ)⁻¹ * (r.char (plaquetteHolonomy U (latticeShift y μ) ν ρ)⁻¹
    * (r.char (plaquetteHolonomy U (latticeShift y ν) μ ρ) * r.char (plaquetteHolonomy U y ν ρ))))

omit [NeZero L] in
theorem continuous_tentUp (r : Flux N) (x : LatticeSite L) (μ ν ρ : Fin 4) : Continuous (tentUp r x μ ν ρ) := by
  have c := fun y α γ => r.continuous_char.comp (continuous_hol (N := N) (L := L) y α γ)
  have d := fun y α γ => r.continuous_char.comp (continuous_hol (N := N) (L := L) y α γ).inv
  exact (c _ _ _).mul ((c _ _ _).mul ((c _ _ _).mul ((d _ _ _).mul (d _ _ _))))

omit [NeZero L] in
theorem continuous_tentDown (r : Flux N) (x : LatticeSite L) (μ ν ρ : Fin 4) : Continuous (tentDown r x μ ν ρ) := by
  have c := fun y α γ => r.continuous_char.comp (continuous_hol (N := N) (L := L) y α γ)
  have d := fun y α γ => r.continuous_char.comp (continuous_hol (N := N) (L := L) y α γ).inv
  exact (c _ _ _).mul ((d _ _ _).mul ((d _ _ _).mul ((c _ _ _).mul (c _ _ _))))

theorem tentUp_glue (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (x : LatticeSite L) {G : LatticeConfig N L → ℂ} (cG : Continuous G)
    (hG : LevelFree ρ (x ρ + 1) G) (r : Flux N) :
    ∫ U, tentUp r x μ ν ρ U * G U ∂latticeHaar N L = (∫ U, r.char (plaquetteHolonomy U x μ ν) * G U ∂latticeHaar N L) / (r.dim : ℂ) ^ 4 := by
  have h := cap_up (F := fun _ : Unit => r) (fun _ _ h => absurd rfl h) hL hμν hμ hν x cG hG () () () () ()
  rw [if_pos ⟨rfl, rfl, rfl, rfl⟩] at h
  refine Eq.trans ?_ h
  exact integral_congr_ae (ae_of_all _ fun U => by simp only [tentUp]; ring)

theorem tentDown_glue (hL : 2 ≤ L) (hμν : μ ≠ ν) (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (y : LatticeSite L) {G : LatticeConfig N L → ℂ} (cG : Continuous G)
    (hG : LevelFree ρ (y ρ) G) (r : Flux N) :
    ∫ U, tentDown r y μ ν ρ U * G U ∂latticeHaar N L
      = (∫ U, r.char (plaquetteHolonomy U (latticeShift y ρ) μ ν) * G U ∂latticeHaar N L) / (r.dim : ℂ) ^ 4 := by
  have h := cap_down (F := fun _ : Unit => r) (fun _ _ h => absurd rfl h) hL hμν hμ hν y cG hG () () () () ()
  rw [if_pos ⟨rfl, rfl, rfl, rfl⟩] at h
  refine Eq.trans ?_ h
  exact integral_congr_ae (ae_of_all _ fun U => by simp only [tentDown]; ring)

omit [NeZero L] in
/-- A cube in the directions `μ, ν, σ` lies at one height in the direction `ρ`. -/
theorem levelFree_tentUp {σ : Fin 4} {h : ZMod L} (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (hσ : σ ≠ ρ) (r : Flux N) {x : LatticeSite L} (hx : x ρ ≠ h) :
    LevelFree ρ h (tentUp r x μ ν σ) :=
  ((levelFree_perp hμ hν (by rwa [shift_of_ne _ hσ.symm])).comp _).mul (((levelFree_perp hμ hσ hx).comp _).mul
    (((levelFree_perp hν hσ (by rwa [shift_of_ne _ hμ.symm])).comp _).mul (((levelFree_perp hμ hσ (by rwa [shift_of_ne _ hν.symm])).inv.comp _).mul
      ((levelFree_perp hν hσ hx).inv.comp _))))

omit [NeZero L] in
theorem levelFree_tentDown {σ : Fin 4} {h : ZMod L} (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (hσ : σ ≠ ρ) (r : Flux N) {x : LatticeSite L} (hx : x ρ ≠ h) :
    LevelFree ρ h (tentDown r x μ ν σ) :=
  ((levelFree_perp hμ hν hx).comp _).mul (((levelFree_perp hμ hσ hx).inv.comp _).mul
    (((levelFree_perp hν hσ (by rwa [shift_of_ne _ hμ.symm])).inv.comp _).mul (((levelFree_perp hμ hσ (by rwa [shift_of_ne _ hν.symm])).comp _).mul
      ((levelFree_perp hν hσ hx).comp _))))

omit [NeZero L] in
/-- A cube between two heights does not see a third. -/
theorem levelFree_tentDown_self {h : ZMod L} (hμ : μ ≠ ρ) (hν : ν ≠ ρ) (r : Flux N) {y : LatticeSite L} (hy : y ρ ≠ h) (hy' : y ρ + 1 ≠ h) :
    LevelFree ρ h (tentDown r y μ ν ρ) :=
  ((levelFree_perp hμ hν hy).comp _).mul (((levelFree_side hμ hy hy').inv.comp _).mul
    (((levelFree_side hν (by rwa [shift_of_ne _ hμ.symm]) (by rwa [shift_of_ne _ hμ.symm])).inv.comp _).mul
      (((levelFree_side hμ (by rwa [shift_of_ne _ hν.symm]) (by rwa [shift_of_ne _ hν.symm])).comp _).mul ((levelFree_side hν hy hy').comp _))))

/-- **Four cubes meet at a face in four dimensions.** With flux `r₁` on the cube above the face `(x; μ, ν)` in the direction `ρ`, `r₂` above in the
direction `σ`, `r₃` below in `ρ`, `r₄` below in `σ`, and any function `f` of the holonomy of the shared face, the integral over all links is one integral
over the group: the four fluxes meet at the face. -/
theorem four_cubes (hL : 3 ≤ L) {σ : Fin 4} (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ) (hμσ : μ ≠ σ) (hνσ : ν ≠ σ) (hρσ : ρ ≠ σ) {x y w : LatticeSite L}
    (hy : latticeShift y ρ = x) (hw : latticeShift w σ = x) {f : SUN N → ℂ} (hf : Continuous f) (r₁ r₂ r₃ r₄ : Flux N) :
    ∫ U, tentUp r₁ x μ ν ρ U * (tentUp r₂ x μ ν σ U * (tentDown r₃ y μ ν ρ U * (tentDown r₄ w μ ν σ U * f (plaquetteHolonomy U x μ ν)))) ∂latticeHaar N L
      = (∫ g, r₁.char g * r₂.char g * r₃.char g * r₄.char g * f g ∂sunHaar N)
          / ((r₁.dim : ℂ) ^ 4 * (r₂.dim : ℂ) ^ 4 * (r₃.dim : ℂ) ^ 4 * (r₄.dim : ℂ) ^ 4) := by
  have hL2 : 2 ≤ L := by omega
  have h1 := one_ne hL2
  have h2 : (2 : ZMod L) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 L).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have hyρ : x ρ = y ρ + 1 := by rw [← hy, shift_self]
  have hyσ : y σ = x σ := by rw [← hy, shift_of_ne _ hρσ.symm]
  have hwσ : x σ = w σ + 1 := by rw [← hw, shift_self]
  have hwρ : w ρ = x ρ := by rw [← hw, shift_of_ne _ hρσ]
  have up : ∀ z : ZMod L, z ≠ z + 1 := fun z h => h1 (by simpa using h)
  have up2 : ∀ z : ZMod L, z ≠ z + 1 + 1 := fun z h => h2 (by linear_combination -h)
  have cc : ∀ r : Flux N, Continuous fun U : LatticeConfig N L => r.char (plaquetteHolonomy U x μ ν) := fun r =>
    r.continuous_char.comp (continuous_hol x μ ν)
  have cf : Continuous fun U : LatticeConfig N L => f (plaquetteHolonomy U x μ ν) := hf.comp (continuous_hol x μ ν)
  have cu : ∀ (r : Flux N) σ', Continuous (tentUp (L := L) r x μ ν σ') := fun r σ' => continuous_tentUp r x μ ν σ'
  have cd : ∀ (r : Flux N) (y' : LatticeSite L) σ', Continuous (tentDown r y' μ ν σ') := fun r y' σ' => continuous_tentDown r y' μ ν σ'
  rw [tentUp_glue hL2 hμν hμρ hνρ x (G := fun U => tentUp r₂ x μ ν σ U * (tentDown r₃ y μ ν ρ U * (tentDown r₄ w μ ν σ U * f (plaquetteHolonomy U x μ ν))))
    ((cu _ _).mul ((cd _ _ _).mul ((cd _ _ _).mul cf)))
    ((levelFree_tentUp hμρ hνρ hρσ.symm r₂ (up _)).mul ((levelFree_tentDown_self hμρ hνρ r₃ (by rw [hyρ]; exact up2 _) (by rw [hyρ]; exact up _)).mul
      ((levelFree_tentDown hμρ hνρ hρσ.symm r₄ (by rw [hwρ]; exact up _)).mul ((levelFree_perp hμρ hνρ (up _)).comp f)))) r₁]
  have e1 : ∀ U : LatticeConfig N L, r₁.char (plaquetteHolonomy U x μ ν) * (tentUp r₂ x μ ν σ U * (tentDown r₃ y μ ν ρ U * (tentDown r₄ w μ ν σ U
      * f (plaquetteHolonomy U x μ ν)))) = tentUp r₂ x μ ν σ U * (tentDown r₃ y μ ν ρ U * (tentDown r₄ w μ ν σ U
      * (r₁.char (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν)))) := fun U => by ring
  simp only [e1]
  rw [tentUp_glue hL2 hμν hμσ hνσ x (G := fun U => tentDown r₃ y μ ν ρ U * (tentDown r₄ w μ ν σ U * (r₁.char (plaquetteHolonomy U x μ ν)
      * f (plaquetteHolonomy U x μ ν)))) ((cd _ _ _).mul ((cd _ _ _).mul ((cc _).mul cf)))
    ((levelFree_tentDown hμσ hνσ hρσ r₃ (by rw [hyσ]; exact up _)).mul ((levelFree_tentDown_self hμσ hνσ r₄ (by rw [hwσ]; exact up2 _)
      (by rw [hwσ]; exact up _)).mul (((levelFree_perp hμσ hνσ (up _)).comp r₁.char).mul ((levelFree_perp hμσ hνσ (up _)).comp f)))) r₂]
  have e2 : ∀ U : LatticeConfig N L, r₂.char (plaquetteHolonomy U x μ ν) * (tentDown r₃ y μ ν ρ U * (tentDown r₄ w μ ν σ U
      * (r₁.char (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν)))) = tentDown r₃ y μ ν ρ U * (tentDown r₄ w μ ν σ U
      * (r₁.char (plaquetteHolonomy U x μ ν) * r₂.char (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν))) := fun U => by ring
  simp only [e2]
  have pρ : LevelFree (N := N) (L := L) ρ (y ρ) fun U => plaquetteHolonomy U x μ ν := levelFree_perp hμρ hνρ (by rw [hyρ]; exact (up _).symm)
  have pσ : LevelFree (N := N) (L := L) σ (w σ) fun U => plaquetteHolonomy U x μ ν := levelFree_perp hμσ hνσ (by rw [hwσ]; exact (up _).symm)
  rw [tentDown_glue hL2 hμν hμρ hνρ y (G := fun U => tentDown r₄ w μ ν σ U * (r₁.char (plaquetteHolonomy U x μ ν) * r₂.char (plaquetteHolonomy U x μ ν)
      * f (plaquetteHolonomy U x μ ν))) ((cd _ _ _).mul (((cc _).mul (cc _)).mul cf))
    ((levelFree_tentDown hμρ hνρ hρσ.symm r₄ (by rw [hwρ, hyρ]; exact (up _).symm)).mul (((pρ.comp r₁.char).mul (pρ.comp r₂.char)).mul (pρ.comp f))) r₃, hy]
  have e3 : ∀ U : LatticeConfig N L, r₃.char (plaquetteHolonomy U x μ ν) * (tentDown r₄ w μ ν σ U * (r₁.char (plaquetteHolonomy U x μ ν)
      * r₂.char (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν))) = tentDown r₄ w μ ν σ U * (r₁.char (plaquetteHolonomy U x μ ν)
      * r₂.char (plaquetteHolonomy U x μ ν) * r₃.char (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν)) := fun U => by ring
  simp only [e3]
  rw [tentDown_glue hL2 hμν hμσ hνσ w (G := fun U => r₁.char (plaquetteHolonomy U x μ ν) * r₂.char (plaquetteHolonomy U x μ ν)
      * r₃.char (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν)) ((((cc _).mul (cc _)).mul (cc _)).mul cf)
    ((((pσ.comp r₁.char).mul (pσ.comp r₂.char)).mul (pσ.comp r₃.char)).mul (pσ.comp f)) r₄, hw]
  have e4 : ∀ U : LatticeConfig N L, r₄.char (plaquetteHolonomy U x μ ν) * (r₁.char (plaquetteHolonomy U x μ ν) * r₂.char (plaquetteHolonomy U x μ ν)
      * r₃.char (plaquetteHolonomy U x μ ν) * f (plaquetteHolonomy U x μ ν)) = (fun g => r₁.char g * r₂.char g * r₃.char g * r₄.char g * f g)
        (plaquetteHolonomy U x μ ν) := fun U => by ring
  simp only [e4]
  rw [face_haar hL2 hμν x (f := fun g => r₁.char g * r₂.char g * r₃.char g * r₄.char g * f g) (((r₁.continuous_char.mul r₂.continuous_char).mul r₃.continuous_char).mul r₄.continuous_char |>.mul hf),
    div_div, div_div, div_div]
  congr 1; ring

/-- **Three cubes of one colour each end on a face that carries nothing.** On the 4D `SU(3)` lattice, one unit of colour through each of three of the four
cubes that meet at a face, and none through the fourth or the face: the integral over all links is `1/81³`. For `SU(2)` an odd number of units cannot
end like this (`RH.CubeGlue.triple`). -/
theorem three_cubes_baryon (hL : 3 ≤ L) {σ : Fin 4} (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ) (hμσ : μ ≠ σ) (hνσ : ν ≠ σ) (hρσ : ρ ≠ σ)
    {x y : LatticeSite L} (hy : latticeShift y ρ = x) :
    ∫ U, tentUp (quark 3) x μ ν ρ U * (tentUp (quark 3) x μ ν σ U * tentDown (quark 3) y μ ν ρ U) ∂latticeHaar 3 L = 1 / 81 ^ 3 := by
  have h := four_cubes hL hμν hμρ hνρ hμσ hνσ hρσ (w := x - Pi.single σ 1) hy (sub_add_cancel x _) (f := fun _ => 1) continuous_const
    (quark 3) (quark 3) (quark 3) (vacuum 3)
  have e : ∀ U : LatticeConfig 3 L, tentDown (vacuum 3) (x - Pi.single σ 1) μ ν σ U = 1 := fun U => by simp only [tentDown, char_vacuum, mul_one]
  simp only [e, mul_one, char_vacuum, baryon] at h
  rw [h]
  show 1 / (((3 : ℕ) : ℂ) ^ 4 * ((3 : ℕ) : ℂ) ^ 4 * ((3 : ℕ) : ℂ) ^ 4 * ((1 : ℕ) : ℂ) ^ 4) = _
  norm_num

end Cube

end RH.ColourGlue
